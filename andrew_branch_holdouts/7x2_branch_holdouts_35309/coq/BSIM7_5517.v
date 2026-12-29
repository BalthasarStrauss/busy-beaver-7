(* BSIM7_5517.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5517) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=278554165866 ops=88746942 p=6 *)
Lemma bsim_5517_00 : halts (TM_from_str "1RB---_0RC0LB_0LD1RE_1LB1RF_0RF1RA_1RD0RG_1RF1RB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 88746958). vm_cast_no_check (eq_refl (Some true)). Qed.
