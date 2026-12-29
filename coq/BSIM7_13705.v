(* BSIM7_13705.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13705) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24102615716632 ops=21126215 p=12 *)
Lemma bsim_13705_00 : halts (TM_from_str "1RB0LC_0RC0RB_1LD1RB_0LE1LF_1LA1RE_0LG---_1LG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21126231). vm_cast_no_check (eq_refl (Some true)). Qed.
