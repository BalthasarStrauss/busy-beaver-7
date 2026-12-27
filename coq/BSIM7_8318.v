(* BSIM7_8318.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8318) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30821412000450 ops=39125534 p=8 *)
Lemma bsim_8318_00 : halts (TM_from_str "1RB1LF_0LC1LD_1LA0RD_1LE1RD_0LC1RC_0LG0LA_---0RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39125550). vm_cast_no_check (eq_refl (Some true)). Qed.
