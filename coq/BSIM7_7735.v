(* BSIM7_7735.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7735) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22658936687 ops=29367841 p=10 *)
Lemma bsim_7735_00 : halts (TM_from_str "1RB1RC_0RC---_1RD0LE_1LC0RG_1LF0RG_1RA0LC_1LD0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29367857). vm_cast_no_check (eq_refl (Some true)). Qed.
