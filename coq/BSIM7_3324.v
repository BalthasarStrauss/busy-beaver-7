(* BSIM7_3324.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3324) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=122684328597 ops=37604279 p=12 *)
Lemma bsim_3324_00 : halts (TM_from_str "1RB1LG_1LC1LG_1RG1LD_1LE1LA_0RF0RA_---1RC_0LB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37604295). vm_cast_no_check (eq_refl (Some true)). Qed.
