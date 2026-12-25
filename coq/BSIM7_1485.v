(* BSIM7_1485.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1485) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16940405408471 ops=24105837 p=12 *)
Lemma bsim_1485_00 : halts (TM_from_str "1RB1LE_1LC0RD_1RD1LA_1RB0RC_0RE0LF_0LA0LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24105853). vm_cast_no_check (eq_refl (Some true)). Qed.
