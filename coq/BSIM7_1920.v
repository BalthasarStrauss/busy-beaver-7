(* BSIM7_1920.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1920) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74899912299 ops=27754656 p=9 *)
Lemma bsim_1920_00 : halts (TM_from_str "1RB0LC_1RC0RA_0LD0RA_1LA0LE_0LG1LF_1LC---_0RA0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 27754672). vm_cast_no_check (eq_refl (Some true)). Qed.
