(* BSIM7_7699.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7699) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7663276952039 ops=471469055 p=6 *)
Lemma bsim_7699_00 : halts (TM_from_str "1RB---_0LC0RB_1LG1LD_1LE1LA_0LF0LE_1RC0RA_1RF1LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 471469071). vm_cast_no_check (eq_refl (Some true)). Qed.
