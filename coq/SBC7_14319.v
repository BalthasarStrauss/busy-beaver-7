(* SBC7_14319.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14319) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14319_00 : ~halts (TM_from_str "1RB0LG_0LC0RD_1RG1LD_1LE1RF_1LA1LB_0RA1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1LG1RD_1RE1LF_1RA1RB_0LA1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14319_01 : ~halts (TM_from_str "1RB0LG_0LC0RE_0LA0RD_1LA0RB_1LF1RA_1LC---_0RF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14319_02 : ~halts (TM_from_str "1RB0LG_0LC0RE_0LA0RD_1RE0LC_1LF1RB_0RF0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_0RA0LD_1LE0RC_1RF1LB_0LF0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14319_03 : ~halts (TM_from_str "1RB0LG_0LC0RE_0LA1RD_0LB1LE_1RF0LC_1LA1RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_0RA1LD_0RB1RE_1LF0RC_1RA1LD_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14319_04 : ~halts (TM_from_str "1RB0LG_0LC0RE_0RD0RB_1LA0RG_1LF1RC_0LA---_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14319_05 : ~halts (TM_from_str "1RB0LG_0LC0RE_0RD1LD_1LA0RF_1LB1RC_0RE0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14319_06 : ~halts (TM_from_str "1RB0LG_0LC0RE_0RF0LD_1LA---_1LC0RE_1LD1RE_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_0LF0RD_1RA---_1RC0LE_1RD1LE_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14319_07 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0RD_0LB---_0RF0LB_1LB0RB_1LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_1RA0LD_0RB---_0LF0RB_1RB0LB_1RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C G [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14319_08 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0RD_0LB---_0RF0RG_1LB0RB_1LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_1RA0LD_0RB---_0LF0LG_1RB0LB_1RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C G [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14319_09 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0RD_0LB0LE_0RF---_0RG1LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_1RA0LD_0RB0RE_0LF---_0LG1RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G B G [0] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14319_10 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0RD_0LB0RG_0RF---_0RG1LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_1RA0LD_0RB0LG_0LF---_0LG1RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G B G [0] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14319_11 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0RD_0RB0LD_1LF---_0RF1RC_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14319_12 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0RD_0RE---_0LF1RG_1RC0LD_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14319_13 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0RD_0RE---_0LF1RG_1RC0LF_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14319_14 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LF1LD_1RC1LA_0LA0RD_---0LA_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_1RF1RD_1LC1RA_0RA0LD_---0RA_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A D [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.
