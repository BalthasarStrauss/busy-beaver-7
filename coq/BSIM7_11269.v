(* BSIM7_11269.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11269) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=227916710487114 ops=46794744 p=9 *)
Lemma bsim_11269_00 : halts (TM_from_str "1RB0LG_0LC1LB_1LE0LD_1LB1LA_1RF0RF_1LB0RE_0RE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 46794760). vm_cast_no_check (eq_refl (Some true)). Qed.
