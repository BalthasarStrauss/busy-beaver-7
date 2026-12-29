(* BSIM7_11907.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11907) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87359768733 ops=34030964 p=12 *)
Lemma bsim_11907_00 : halts (TM_from_str "1RB1LF_1RC1RD_0LD0RE_0RB1LE_0LA0LB_1LD0LG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34030980). vm_cast_no_check (eq_refl (Some true)). Qed.
