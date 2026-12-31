(* BSIM7_16039.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16039) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16012006144439 ops=20094893 p=7 *)
Lemma bsim_16039_00 : halts (TM_from_str "1RB1RA_1LC0RA_1LG0LD_1RE1LF_1LF---_1LA1LC_1LE1LD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20094909). vm_cast_no_check (eq_refl (Some true)). Qed.
