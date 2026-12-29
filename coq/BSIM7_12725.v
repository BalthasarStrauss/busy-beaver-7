(* BSIM7_12725.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12725) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=122914255204626 ops=33861057 p=8 *)
Lemma bsim_12725_00 : halts (TM_from_str "1RB0LC_1LC0LC_1RD1LB_0RG1LE_0LA1RF_---1RD_1LE0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 33861073). vm_cast_no_check (eq_refl (Some true)). Qed.
