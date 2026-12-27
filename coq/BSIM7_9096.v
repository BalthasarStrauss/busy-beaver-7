(* BSIM7_9096.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9096) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42668942375 ops=23511192 p=12 *)
Lemma bsim_9096_00 : halts (TM_from_str "1RB1LG_1RC1RD_1LD0RB_---1RE_1RF1LE_1LE1RG_0LD0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23511208). vm_cast_no_check (eq_refl (Some true)). Qed.
