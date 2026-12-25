(* BSIM7_714.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 714) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73789839704096 ops=36061738 p=12 *)
Lemma bsim_714_00 : halts (TM_from_str "1RB1LB_1LC0RF_1RF1LD_1LE0LA_0LB1LG_0RC1RA_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36061754). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=43504872806057 ops=36125960 p=10 *)
Lemma bsim_714_01 : halts (TM_from_str "1RB0RG_0RC0RA_1RD0LE_1LE0RG_0LF0LD_1RA1RB_0RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36125976). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=175922095337911 ops=36176153 p=12 *)
Lemma bsim_714_02 : halts (TM_from_str "1RB---_0RC0LG_1LD1RG_0LE1LC_1RD1LF_0RB0LE_1LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36176169). vm_cast_no_check (eq_refl (Some true)). Qed.
