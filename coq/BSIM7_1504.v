(* BSIM7_1504.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1504) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25001080051871 ops=24330720 p=8 *)
Lemma bsim_1504_00 : halts (TM_from_str "1RB1LG_1LC0LA_1RF0RD_0RC0LE_1LF1RD_1LB0RE_0RC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24330736). vm_cast_no_check (eq_refl (Some true)). Qed.
