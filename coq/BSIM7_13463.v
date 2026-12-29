(* BSIM7_13463.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13463) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=351843897051120 ops=42076153 p=12 *)
Lemma bsim_13463_00 : halts (TM_from_str "1RB0LB_1LC1RF_1RE0RD_1RG1LC_1LF1RC_1LA0LF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42076169). vm_cast_no_check (eq_refl (Some true)). Qed.
