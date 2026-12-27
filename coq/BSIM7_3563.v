(* BSIM7_3563.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3563) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90287779406256 ops=33492005 p=12 *)
Lemma bsim_3563_00 : halts (TM_from_str "1RB1LF_1RC0RA_0RD0LD_1LE0RG_0LA---_1LC0LC_0LE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33492021). vm_cast_no_check (eq_refl (Some true)). Qed.
