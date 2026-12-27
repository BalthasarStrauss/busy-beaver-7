(* BSIM7_4830.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4830) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98165614027 ops=30020420 p=6 *)
Lemma bsim_4830_00 : halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0LF_1RA1LC_0RG---_0RG1LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 30020436). vm_cast_no_check (eq_refl (Some true)). Qed.
