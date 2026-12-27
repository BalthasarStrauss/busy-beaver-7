(* BSIM7_3381.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3381) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113117939111503 ops=38676616 p=12 *)
Lemma bsim_3381_00 : halts (TM_from_str "1RB0LC_1RC1RB_1LD0RF_1LA1RE_1RB0RC_1RG1RE_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38676632). vm_cast_no_check (eq_refl (Some true)). Qed.
