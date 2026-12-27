(* BSIM7_7029.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7029) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=275081629710967 ops=33024879 p=12 *)
Lemma bsim_7029_00 : halts (TM_from_str "1RB0LA_0RC1LE_1LD1RB_0LE1LG_0LF0RC_1RG1LD_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33024895). vm_cast_no_check (eq_refl (Some true)). Qed.
