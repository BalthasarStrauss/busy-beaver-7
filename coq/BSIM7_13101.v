(* BSIM7_13101.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13101) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3340625880482 ops=38896930 p=8 *)
Lemma bsim_13101_00 : halts (TM_from_str "1RB0LC_0RC1LG_0LD0RA_1LE0RD_0LF1LF_1LA0RB_---1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38896946). vm_cast_no_check (eq_refl (Some true)). Qed.
