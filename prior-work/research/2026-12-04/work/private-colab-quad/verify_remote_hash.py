import hashlib, pathlib; print('Result SHA256',hashlib.sha256(pathlib.Path('/content/private-quad/result.json').read_bytes()).hexdigest())
