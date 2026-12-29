(* BSIM7_12940.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12940) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100918254734972 ops=41727430 p=12 *)
Lemma bsim_12940_00 : halts (TM_from_str "1RB0RF_1LC0LC_1RD1LB_0RC1RE_1RG1RA_1RE1RF_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41727446). vm_cast_no_check (eq_refl (Some true)). Qed.
