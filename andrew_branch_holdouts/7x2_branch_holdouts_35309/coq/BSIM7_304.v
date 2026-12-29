(* BSIM7_304.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 304) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19553290148 ops=578611 p=12 *)
Lemma bsim_304_00 : halts (TM_from_str "1RB1RE_1LC---_1RA1LD_1LC0LD_0RF0RD_1RG0RD_1RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 578627). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16796342821 ops=579186 p=12 *)
Lemma bsim_304_01 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LG_1LG0LE_0LF---_1RA0LB_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 579202). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16796342811 ops=579186 p=12 *)
Lemma bsim_304_02 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LG_1LG0LE_0LF---_1RA0RG_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 579202). vm_cast_no_check (eq_refl (Some true)). Qed.
