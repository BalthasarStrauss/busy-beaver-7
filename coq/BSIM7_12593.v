(* BSIM7_12593.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12593) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19057482360 ops=40797862 p=12 *)
Lemma bsim_12593_00 : halts (TM_from_str "1RB1RG_1LC0RF_1RC1RD_1RB1RE_1LF1LB_1RA0LE_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40797878). vm_cast_no_check (eq_refl (Some true)). Qed.
