(* BSIM7_6914.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6914) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1169718541832 ops=230171414 p=6 *)
Lemma bsim_6914_00 : halts (TM_from_str "1RB0RE_1RC0RA_1LD1RB_0RE0LD_0LC1RF_0RB1RG_0RC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 230171430). vm_cast_no_check (eq_refl (Some true)). Qed.
