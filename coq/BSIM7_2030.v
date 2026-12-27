(* BSIM7_2030.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2030) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7397748523562 ops=29158398 p=12 *)
Lemma bsim_2030_00 : halts (TM_from_str "1RB0RB_1LC0RA_1RB1RD_1RC1RE_0LF---_0LD0LG_1LF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29158414). vm_cast_no_check (eq_refl (Some true)). Qed.
