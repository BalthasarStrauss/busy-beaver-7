(* BSIM7_11478.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11478) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72593028122010 ops=47477439 p=8 *)
Lemma bsim_11478_00 : halts (TM_from_str "1RB0LC_1RC0RF_1RD0LC_1LE1RG_0RF1LA_---1RB_1LE0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 47477455). vm_cast_no_check (eq_refl (Some true)). Qed.
