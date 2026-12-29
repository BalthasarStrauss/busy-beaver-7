(* BSIM7_993.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 993) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=197207564845 ops=1966730 p=12 *)
Lemma bsim_993_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_1LE0LD_1RG0LF_0LC---_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1966746). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=197207564847 ops=1966730 p=12 *)
Lemma bsim_993_01 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_1LE0LE_1RG0LF_0LC---_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1966746). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=147907447209 ops=1966730 p=12 *)
Lemma bsim_993_02 : halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0RD_1LF0LE_1LG0LB_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1966746). vm_cast_no_check (eq_refl (Some true)). Qed.
