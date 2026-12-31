(* SBC7_19392.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19392) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19392_00 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD---_1LF0RE_1RD1LB_0RE1LA_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD---_1RF0LE_1LD1RB_0LE1RA_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19392_01 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD---_1RE0RD_1LF0RG_0RD1LA_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD---_1LE0LD_1RF0LG_0LD1RA_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19392_02 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD0RE_1LF1RE_1RC0RB_0LB0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD0LE_1RF1LE_1LC0LB_0RB0RF_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B F [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19392_03 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD0RE_1LG1RE_1RF0RB_0RD---_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD0LE_1RG1LE_1LF0LB_0LD---_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B G [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19392_04 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD0RD_0LE1RF_1RF1RB_0RC1LE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD0LD_0RE1LF_1LF1LB_0LC1RE_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19392_05 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD1LB_1RD0RE_1RF1RE_1LA1LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD1RB_1LD0LE_1LF1LE_1RA1RD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19392_06 : ~halts (TM_from_str "1RB1LC_0LA0LG_1RD0RC_1LE1RA_1LF0LE_1LB---_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1LD0LC_1RE1LA_1RF0RE_1RB---_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19392_07 : ~halts (TM_from_str "1RB1LC_0LA0LG_1RD1RE_1RF0RE_0RD0LE_1LB0RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_19392_08 : ~halts (TM_from_str "1RB1LC_0LA0RB_1LD0LF_0RE0LG_0RF1RE_1LB1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LB_1RD0RF_0LE0RG_0LF1LE_1RB1LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A B [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_19392_09 : ~halts (TM_from_str "1RB1LC_0LA0RC_0LD1RE_1LE1LB_1RB0RF_1LC0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19392_10 : ~halts (TM_from_str "1RB1LC_0LA0RC_0RD0LE_1LE1RC_0LF0RA_1LA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LC_0LD0RE_1RE1LC_0RF0LA_1RA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19392_11 : ~halts (TM_from_str "1RB1LC_0LA0RC_0RD0RG_1LF1RE_1RC0LC_0LE0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_19392_12 : ~halts (TM_from_str "1RB1LC_0LA0RC_1LD1RF_0LE0RG_1RA0RB_0RD0RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_19392_13 : ~halts (TM_from_str "1RB1LC_0LA0RC_1LD1RF_0LE0RG_1RA1RB_0RD0RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_19392_14 : ~halts (TM_from_str "1RB1LC_0LA0RC_1LD1RF_0LE0RG_1RA1RB_0RD1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.
