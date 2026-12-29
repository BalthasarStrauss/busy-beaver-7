(* BSIM7_13190.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13190) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3393178156153 ops=29963270 p=8 *)
Lemma bsim_13190_00 : halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_0RD0LB_1RB1RF_0RB1LA_1LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29963286). vm_cast_no_check (eq_refl (Some true)). Qed.
