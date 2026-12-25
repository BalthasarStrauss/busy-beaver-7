(* BSIM7_999.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 999) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92914499399121 ops=35501385 p=7 *)
Lemma bsim_999_00 : halts (TM_from_str "1RB0LA_0RC0RG_1LD0RE_1LA1LF_0RF1RC_0LG---_1RA0RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 35501401). vm_cast_no_check (eq_refl (Some true)). Qed.
