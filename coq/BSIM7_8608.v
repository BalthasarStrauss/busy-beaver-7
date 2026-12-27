(* BSIM7_8608.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8608) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50923344053636 ops=31935923 p=8 *)
Lemma bsim_8608_00 : halts (TM_from_str "1RB1LC_1LA0RG_0LD---_1LE0LE_1LF0LA_0LB0RB_1RB0RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31935939). vm_cast_no_check (eq_refl (Some true)). Qed.
