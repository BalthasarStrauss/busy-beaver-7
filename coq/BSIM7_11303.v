(* BSIM7_11303.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11303) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=182470793025319 ops=46821721 p=8 *)
Lemma bsim_11303_00 : halts (TM_from_str "1RB1RC_0RC1LG_1LD0RE_0LE---_1RA0RF_1LD0LD_1LE0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
