(* BSIM7_2482.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2482) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15906551134304 ops=17141418 p=12 *)
Lemma bsim_2482_00 : halts (TM_from_str "1RB0LF_1LC0LE_1LD0LC_1RB0LC_---1RF_1RG0RB_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17141434). vm_cast_no_check (eq_refl (Some true)). Qed.
