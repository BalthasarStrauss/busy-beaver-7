(* BSIM7_7460.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7460) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41559972179653 ops=22512315 p=12 *)
Lemma bsim_7460_00 : halts (TM_from_str "1RB1LB_1RC1LD_0RD0LG_1LE1RF_1LB---_0RC0RF_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22512331). vm_cast_no_check (eq_refl (Some true)). Qed.
