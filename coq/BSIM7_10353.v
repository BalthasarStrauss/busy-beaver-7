(* BSIM7_10353.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10353) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=398478925505342 ops=44109442 p=12 *)
Lemma bsim_10353_00 : halts (TM_from_str "1RB0LE_1LC1RC_0LA1RD_0RF1LA_1RA0RB_---1RG_0RC0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44109458). vm_cast_no_check (eq_refl (Some true)). Qed.
