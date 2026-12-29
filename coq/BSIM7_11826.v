(* BSIM7_11826.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11826) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2761707645861 ops=27747253 p=12 *)
Lemma bsim_11826_00 : halts (TM_from_str "1RB0LA_1RC0RB_1RD0LF_0RE1LE_1LC1LA_---1LG_1LG0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27747269). vm_cast_no_check (eq_refl (Some true)). Qed.
