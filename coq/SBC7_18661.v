(* SBC7_18661.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18661) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18661_00 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD1RG_0LE0RA_1LF1RE_0RE0LA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G A [0] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_18661_01 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD---_0LF1RA_0LD0RC_1RA0LE_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_18661_02 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD---_0LF1RA_0LD0RC_1RE0LE_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18661_03 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0LA_0RA1LA_1LF0LD_1RB---_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18661_04 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0LF_1RA0RE_1RC1LF_0LA0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18661_05 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RA_0LF0LE_1LD1LF_0RA0RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18661_06 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RA_1RC0LE_1LD1LF_0RA0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18661_07 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RD_0RE0LD_1LF1RA_0LC---_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_18661_08 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RD_1RF1LA_0LD0LG_0LG---_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G D [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_18661_09 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RD_1RF1LA_0LD0LG_1LG---_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G D [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=011111 d1a=- *)
Lemma sbc7_18661_10 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RE_0LE0LA_1RA0LF_1LD0RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=011111 d1a=- *)
Lemma sbc7_18661_11 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RE_0LE0LA_1RA0LF_1LD0RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18661_12 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RE_1RA0LE_0RG1RF_0RA---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18661_13 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RE_1RD0LE_0RG1RF_0RA---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18661_14 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RG_0RE0LD_1LF1RA_0LC---_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
