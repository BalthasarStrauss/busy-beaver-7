(* BSIM7_15601.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15601) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=179315921015502 ops=26768629 p=8 *)
Lemma bsim_15601_00 : halts (TM_from_str "1RB0LC_1LA1RF_1RC1LD_1LF0RE_0LA1RD_---1LG_1LB1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26768645). vm_cast_no_check (eq_refl (Some true)). Qed.
