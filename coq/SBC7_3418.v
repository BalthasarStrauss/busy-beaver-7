(* SBC7_3418.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3418) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3418_00 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_0LF1LA_0LD---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3418_01 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_0LF1LA_0LG---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3418_02 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_0LF1LA_0RA---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3418_03 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_0LF1LA_0RB---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3418_04 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_0LF1LA_0RC---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3418_05 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_0LF1LA_0RD---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3418_06 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_0LF1LA_1LA---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3418_07 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_0LF1LA_1RC---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3418_08 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_0LF1LA_1RD---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3418_09 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_0LF1LA_1RG---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3418_10 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_1LF1LA_0LA---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3418_11 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_1LF1LA_0LB---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3418_12 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_1LF1LA_0LC---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3418_13 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_1LF1LA_0LD---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3418_14 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_1LF1LA_0RD---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
