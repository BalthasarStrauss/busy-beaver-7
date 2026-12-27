(* BSIM7_5019.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5019) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36244760418 ops=27809523 p=12 *)
Lemma bsim_5019_00 : halts (TM_from_str "1RB1RD_0LC1RA_1RB1LC_0RB0LE_1RF1LD_1RG1LC_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27809539). vm_cast_no_check (eq_refl (Some true)). Qed.
