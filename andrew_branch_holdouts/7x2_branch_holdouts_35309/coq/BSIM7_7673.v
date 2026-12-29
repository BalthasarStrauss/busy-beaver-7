(* BSIM7_7673.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7673) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14433829218 ops=460014379 p=12 *)
Lemma bsim_7673_00 : halts (TM_from_str "1RB1RD_0RC0LA_1RD0RG_1LE1RB_0LF0LD_0RC0LE_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 460014395). vm_cast_no_check (eq_refl (Some true)). Qed.
