(* BSIM7_992.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 992) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=149849240459 ops=1947694 p=12 *)
Lemma bsim_992_00 : halts (TM_from_str "1RB1RG_1RC0LG_1LD---_1RE1LD_1LF1LE_1RA0LE_1RG0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1947710). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=147906839117 ops=1966730 p=12 *)
Lemma bsim_992_01 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_1LE0LD_1LG0LF_0LC---_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1966746). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=147906028359 ops=1966730 p=12 *)
Lemma bsim_992_02 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_1LE0LD_1LG0LF_0LC---_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1966746). vm_cast_no_check (eq_refl (Some true)). Qed.
