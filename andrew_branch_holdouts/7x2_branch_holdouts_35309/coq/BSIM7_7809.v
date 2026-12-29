(* BSIM7_7809.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7809) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3906316071999139 ops=483753406 p=12 *)
Lemma bsim_7809_00 : halts (TM_from_str "1RB1LG_0LC0LD_1RF1LA_1LB0RE_1RD0RF_1RE0LC_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 483753422). vm_cast_no_check (eq_refl (Some true)). Qed.
