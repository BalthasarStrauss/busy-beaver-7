(* BSIM7_7354.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7354) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4243434215257662 ops=283715633 p=12 *)
Lemma bsim_7354_00 : halts (TM_from_str "1RB0RF_1LC0RC_1RE0LD_1LB0LG_0RE0RA_0LC---_1RB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 283715649). vm_cast_no_check (eq_refl (Some true)). Qed.
