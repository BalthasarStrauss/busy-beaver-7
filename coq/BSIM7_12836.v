(* BSIM7_12836.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12836) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49558529969048 ops=28372375 p=8 *)
Lemma bsim_12836_00 : halts (TM_from_str "1RB0RD_1RC0RA_1LD1RE_1RA0LE_0RG1RF_0LG---_1LD0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28372391). vm_cast_no_check (eq_refl (Some true)). Qed.
