(* BSIM7_9834.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9834) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84285743456 ops=43080938 p=6 *)
Lemma bsim_9834_00 : halts (TM_from_str "1RB0LF_1RC0LC_1LD1RF_1LE0LD_0RA0LE_1RE1RG_0RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 43080954). vm_cast_no_check (eq_refl (Some true)). Qed.
