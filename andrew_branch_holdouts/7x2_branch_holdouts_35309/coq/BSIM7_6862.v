(* BSIM7_6862.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6862) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19877019463 ops=224447988 p=11 *)
Lemma bsim_6862_00 : halts (TM_from_str "1RB1LA_0RC1RE_1LD0RB_1RA0LD_0RF1RC_1RG---_1RA1LF") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 224448004). vm_cast_no_check (eq_refl (Some true)). Qed.
