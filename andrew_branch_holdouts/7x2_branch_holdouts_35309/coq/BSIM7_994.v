(* BSIM7_994.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 994) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147906636451 ops=1966730 p=12 *)
Lemma bsim_994_00 : halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0RD_1LF0LE_1LG0LB_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1966746). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=197208172937 ops=1966730 p=12 *)
Lemma bsim_994_01 : halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0RD_1LF0LE_1RG0LB_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1966746). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=197208172939 ops=1966730 p=12 *)
Lemma bsim_994_02 : halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0RD_1LF0LF_1RG0LB_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1966746). vm_cast_no_check (eq_refl (Some true)). Qed.
