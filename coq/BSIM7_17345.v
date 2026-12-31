(* BSIM7_17345.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17345) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91789115834674 ops=23538022 p=12 *)
Lemma bsim_17345_00 : halts (TM_from_str "1RB1RC_1LC0RE_0RA1LD_1RC0LD_---1RF_0RG1LC_1RD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23538038). vm_cast_no_check (eq_refl (Some true)). Qed.
