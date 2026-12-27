(* BSIM7_7853.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7853) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116448709497534 ops=32556226 p=12 *)
Lemma bsim_7853_00 : halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RF0RG_0RA1RD_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32556242). vm_cast_no_check (eq_refl (Some true)). Qed.
