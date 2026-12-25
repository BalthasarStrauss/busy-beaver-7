(* BSIM7_1225.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1225) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13904945325713 ops=21070587 p=7 *)
Lemma bsim_1225_00 : halts (TM_from_str "1RB1LF_1RC1RG_0RD0RF_1LE0RB_1LC1LF_1LD0LA_---1RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21070603). vm_cast_no_check (eq_refl (Some true)). Qed.
