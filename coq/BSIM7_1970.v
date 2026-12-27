(* BSIM7_1970.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1970) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39331000595003 ops=28363806 p=10 *)
Lemma bsim_1970_00 : halts (TM_from_str "1RB0RE_0LC---_1RE1LD_1LC0LD_1RD1RF_0RG1RF_1RC1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28363822). vm_cast_no_check (eq_refl (Some true)). Qed.
