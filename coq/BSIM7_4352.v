(* BSIM7_4352.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4352) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=149225861953737 ops=31851256 p=7 *)
Lemma bsim_4352_00 : halts (TM_from_str "1RB---_0LC0RB_1RF1RD_1LE0RA_1RC0LE_0RG1RB_0LD0RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31851272). vm_cast_no_check (eq_refl (Some true)). Qed.
