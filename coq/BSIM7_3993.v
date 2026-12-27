(* BSIM7_3993.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3993) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38307941316184 ops=32743847 p=12 *)
Lemma bsim_3993_00 : halts (TM_from_str "1RB0RD_1RC1RF_1LD0RE_1LA1LC_1RB0LC_1RG0LA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32743863). vm_cast_no_check (eq_refl (Some true)). Qed.
