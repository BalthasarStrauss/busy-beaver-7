(* BSIM7_2367.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2367) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75988001913735 ops=32890088 p=12 *)
Lemma bsim_2367_00 : halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_1LF1LE_0RC0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32890104). vm_cast_no_check (eq_refl (Some true)). Qed.
