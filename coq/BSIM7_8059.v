(* BSIM7_8059.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8059) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=166201743383 ops=29782082 p=12 *)
Lemma bsim_8059_00 : halts (TM_from_str "1RB0RC_0RC1RA_1RD0LC_1LE1RG_---0LF_0LA1LA_0RD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29782098). vm_cast_no_check (eq_refl (Some true)). Qed.
