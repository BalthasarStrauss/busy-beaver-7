(* BSIM7_3430.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3430) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30821398375074 ops=39125534 p=8 *)
Lemma bsim_3430_00 : halts (TM_from_str "1RB1LG_0LC1LF_1LA0RD_1LE1RD_0LC1RC_---1RD_1LF0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39125550). vm_cast_no_check (eq_refl (Some true)). Qed.
