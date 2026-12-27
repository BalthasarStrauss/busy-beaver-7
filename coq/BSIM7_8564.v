(* BSIM7_8564.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8564) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98956187010836 ops=25964665 p=12 *)
Lemma bsim_8564_00 : halts (TM_from_str "1RB0LD_0RC1LG_1LD0RG_1RA1LE_0LD1LF_0LC1RC_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25964681). vm_cast_no_check (eq_refl (Some true)). Qed.
