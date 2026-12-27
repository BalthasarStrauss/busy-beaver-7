(* BSIM7_2902.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2902) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9964939171701 ops=36508132 p=8 *)
Lemma bsim_2902_00 : halts (TM_from_str "1RB1LG_0RC0RF_0LD1LE_1LE0LE_1LA0LD_0RB1RB_1LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 36508148). vm_cast_no_check (eq_refl (Some true)). Qed.
