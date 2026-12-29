(* BSIM7_13347.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13347) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25538153316789 ops=24956489 p=12 *)
Lemma bsim_13347_00 : halts (TM_from_str "1RB0RF_1LC0RB_1RF1LD_1RE0LD_1RA0RC_1LG1RD_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24956505). vm_cast_no_check (eq_refl (Some true)). Qed.
