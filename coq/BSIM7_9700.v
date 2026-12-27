(* BSIM7_9700.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9700) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=281176376876566 ops=36090051 p=6 *)
Lemma bsim_9700_00 : halts (TM_from_str "1RB0LA_1RC1RF_0LD0RG_0LF0RE_1LE1LA_1RA0RD_---1LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 36090067). vm_cast_no_check (eq_refl (Some true)). Qed.
