(* BSIM7_2800.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2800) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63417567327606 ops=35110996 p=12 *)
Lemma bsim_2800_00 : halts (TM_from_str "1RB1LE_1LC---_1LD1LB_0RA0RF_1LF0LD_1RG0LC_0RG1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35111012). vm_cast_no_check (eq_refl (Some true)). Qed.
