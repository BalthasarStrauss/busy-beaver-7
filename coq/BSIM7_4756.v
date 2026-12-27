(* BSIM7_4756.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4756) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79799708025 ops=21211789 p=12 *)
Lemma bsim_4756_00 : halts (TM_from_str "1RB1RF_0LC1RA_0LF1RD_0LE1LA_---1LC_0RA1LG_1LE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21211805). vm_cast_no_check (eq_refl (Some true)). Qed.
