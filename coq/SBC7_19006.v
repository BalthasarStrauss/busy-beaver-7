(* SBC7_19006.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19006) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=111011 d1=111111 d1a=11 *)
Lemma sbc7_19006_00 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD---_1LE0LF_1RD1LC_0RG1LA_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD---_1RE0RF_1LD1RC_0LG1RA_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [0;1] [1] [1;1;1;0;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_19006_01 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD0LB_1RA0LC_0LF1RA_1LC0RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD0RB_1LA0RC_0RF1LA_1RC0LG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [1;0;1] [0] [1;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_19006_02 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD0LB_1RA0LC_0LF1RA_1LC0RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD0RB_1LA0RC_0RF1LA_1RC0LG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [1;0;1] [0] [1;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_19006_03 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD0LB_1RA0LC_0LF1RA_1LC1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD0RB_1LA0RC_0RF1LA_1RC1LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [1;0;1] [0] [1;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_19006_04 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD0LB_1RA0LC_0LF1RA_1LC1RG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD0RB_1LA0RC_0RF1LA_1RC1LG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [1;0;1] [0] [1;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19006_05 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD0RF_0LA0LD_0LF---_0LG1RA_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD0LF_0RA0RD_0RF---_0RG1LA_1LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19006_06 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD0RF_0LA0LD_0LF---_0LG1RA_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD0LF_0RA0RD_0RF---_0RG1LA_1LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19006_07 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RA_0LE1LC_0LF0LD_1LB0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD1LA_0RE1RC_0RF0RD_1RB0LG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19006_08 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RA_0LE1LC_0LF0LD_1LB1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD1LA_0RE1RC_0RF0RD_1RB1LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19006_09 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RA_0LE1LC_0LF0LD_1RG1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD1LA_0RE1RC_0RF0RD_1LG1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19006_10 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RD_0LE0LG_0RA0LC_1RG---_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19006_11 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RE_0LE1RA_1RB1LF_0LE0RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19006_12 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RG_0LA0LB_0LF0RB_1LD---_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19006_13 : ~halts (TM_from_str "1RB0RE_0RC0RG_0LD1LE_0LE0RF_1RA0RF_1LC1RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19006_14 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LC0LD_1RB0LE_0LF1RC_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LG_1RC0RD_1LB0RE_0RF1LC_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.
