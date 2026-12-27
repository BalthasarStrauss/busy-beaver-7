(* BSIM7_10404.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10404) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=253602718012717 ops=44416240 p=8 *)
Lemma bsim_10404_00 : halts (TM_from_str "1RB1LD_1RC0RF_1LD0RG_1RG0LE_---1LF_0LD1RD_0RA0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 44416256). vm_cast_no_check (eq_refl (Some true)). Qed.
