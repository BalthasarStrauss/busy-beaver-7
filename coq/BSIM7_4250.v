(* BSIM7_4250.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4250) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25538638247928 ops=32743847 p=12 *)
Lemma bsim_4250_00 : halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_1LE1LC_1RB1LD_1RG1RB_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32743863). vm_cast_no_check (eq_refl (Some true)). Qed.
