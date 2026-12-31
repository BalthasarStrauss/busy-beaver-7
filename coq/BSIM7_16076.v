(* BSIM7_16076.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16076) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28756190653883 ops=20011753 p=12 *)
Lemma bsim_16076_00 : halts (TM_from_str "1RB1LB_1RC0LA_1RD1RD_1LA1RE_---1RF_0RG1RG_0LA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20011769). vm_cast_no_check (eq_refl (Some true)). Qed.
