(* BSIM7_11373.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11373) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21474857004 ops=47100178 p=12 *)
Lemma bsim_11373_00 : halts (TM_from_str "1RB0LC_1RC1RD_0RD1LC_1RE1RA_1LF---_0LG1LF_0LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47100194). vm_cast_no_check (eq_refl (Some true)). Qed.
