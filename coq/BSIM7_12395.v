(* BSIM7_12395.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12395) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89450523397 ops=38595040 p=12 *)
Lemma bsim_12395_00 : halts (TM_from_str "1RB1RF_0LC1RE_1RB1LD_1LC0LA_1RG1RA_0RA1LD_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38595056). vm_cast_no_check (eq_refl (Some true)). Qed.
