(* BSIM7_6580.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6580) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=580481797625799 ops=123245157 p=12 *)
Lemma bsim_6580_00 : halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0RD_1LF1RG_1LG0LB_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 123245173). vm_cast_no_check (eq_refl (Some true)). Qed.
