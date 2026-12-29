(* BSIM7_13889.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13889) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19915146992222 ops=22147559 p=12 *)
Lemma bsim_13889_00 : halts (TM_from_str "1RB0LG_1RC0RA_1RD0RF_1LE---_1LA1LF_1RA0LC_1LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22147575). vm_cast_no_check (eq_refl (Some true)). Qed.
