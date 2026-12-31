(* SBC7_18555.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18555) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_18555_00 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_1LF0LB_1RC1RG_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_18555_01 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_1LF0LB_1RF1RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_18555_02 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_1LF0LB_1RG1LG_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_18555_03 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_1LF0LB_1RG1RF_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_18555_04 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_1LF0LB_1RG1RF_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_18555_05 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_1LF0LB_1RG1RF_0LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_18555_06 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_1LF0LB_1RG1RF_0LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_18555_07 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_1LF0LB_1RG1RF_1RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_18555_08 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_1LF0LB_1RG1RF_1RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_18555_09 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_1LF0LB_1RG1RG_0LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_18555_10 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_1LF0LB_1RG1RG_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_18555_11 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_1LF0LB_1RG1RG_1RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18555_12 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA0RF_1LF0LB_1LG0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D A [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18555_13 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RF_0RC0RF_0LC0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18555_14 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RF_0RC0RF_0LC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
