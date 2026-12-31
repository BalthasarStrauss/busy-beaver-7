(* BSIM7_17189.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17189) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39410985980 ops=23996355 p=12 *)
Lemma bsim_17189_00 : halts (TM_from_str "1RB0LG_1LC1RF_1RD1LB_---0RE_0LG1RB_1LD1LA_1RC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23996371). vm_cast_no_check (eq_refl (Some true)). Qed.
