(* BSIM7_6125.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6125) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47618497889735 ops=25305708 p=7 *)
Lemma bsim_6125_00 : halts (TM_from_str "1RB1RG_1LC0RF_0RA0LD_0LE1RB_1RC0LC_0RD0RA_1RC---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25305724). vm_cast_no_check (eq_refl (Some true)). Qed.
