(* BSIM7_17893.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17893) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=195709692752 ops=20374730 p=6 *)
Lemma bsim_17893_00 : halts (TM_from_str "1RB0LG_1RC0RE_1LD---_1LE1LD_1LF0RA_1RE1LA_0LF0LG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 20374746). vm_cast_no_check (eq_refl (Some true)). Qed.
