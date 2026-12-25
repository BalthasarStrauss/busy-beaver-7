(* BSIM7_291.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 291) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=188236385870983 ops=60110897 p=12 *)
Lemma bsim_291_00 : halts (TM_from_str "1RB0RF_0RC1RE_1RD0RC_1LE0LD_1RA0LD_1RA0RG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 60110913). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=230221038289433 ops=64872698 p=12 *)
Lemma bsim_291_01 : halts (TM_from_str "1RB---_1RC1RF_1LD1LE_1LF0LE_1LB0LD_0RG1RG_1RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 64872714). vm_cast_no_check (eq_refl (Some true)). Qed.
