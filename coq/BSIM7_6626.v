(* BSIM7_6626.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6626) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98453418437770 ops=36867005 p=9 *)
Lemma bsim_6626_00 : halts (TM_from_str "1RB1LE_1RC1LB_1RD0LD_1RE0LB_1RF0RG_1LB1RA_---0RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 36867021). vm_cast_no_check (eq_refl (Some true)). Qed.
