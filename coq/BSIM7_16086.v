(* BSIM7_16086.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16086) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5093650007148 ops=20086506 p=12 *)
Lemma bsim_16086_00 : halts (TM_from_str "1RB0RC_1LC1RG_1RF0LD_0LE1LD_1LF1LC_1RA1RF_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20086522). vm_cast_no_check (eq_refl (Some true)). Qed.
