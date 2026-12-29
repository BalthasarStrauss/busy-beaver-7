(* BSIM7_356.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 356) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=148644423003 ops=2166841 p=12 *)
Lemma bsim_356_00 : ~ halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1RG_1LA0RE_0LE---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 2166857). vm_cast_no_check (eq_refl (Some false)). Qed.
