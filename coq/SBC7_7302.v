(* SBC7_7302.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7302) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=011011 d1a=01101 *)
Lemma sbc7_7302_00 : ~halts (TM_from_str "1RB1LB_1LC---_0RC0LD_1LE0LA_1LF0RG_1RE0LA_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_0LC0RD_1RE0RA_1RF0LG_1LE0RA_0LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_7302_01 : ~halts (TM_from_str "1RB1LB_1LC---_0RE0LD_0LB1LG_1RF1RE_0RG0RC_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7302_02 : ~halts (TM_from_str "1RB1LB_1LC---_0RE0LD_1LE0LF_1LF0RF_0LG0RC_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_0LE0RD_1RE0RF_1RF0LF_0RG0LC_1LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7302_03 : ~halts (TM_from_str "1RB1LB_1LC---_0RF0LD_0LE0LA_1RF1LE_1RG0LG_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_0LF0RD_0RE0RA_1LF1RE_1LG0RG_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_7302_04 : ~halts (TM_from_str "1RB1LB_1LC---_0RG0LD_1LE1LF_0RF0RC_0RA0LB_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=011011 d1a=- *)
Lemma sbc7_7302_05 : ~halts (TM_from_str "1RB1LB_1LC---_1LD0LB_0LE0LA_1RD0RF_1RG1LC_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_1RD0RB_0RE0RA_1LD0LF_1LG1RC_0LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_7302_06 : ~halts (TM_from_str "1RB1LB_1LC---_1LD0LB_0LE0LA_1RD0RF_1RG1LC_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_1RD0RB_0RE0RA_1LD0LF_1LG1RC_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7302_07 : ~halts (TM_from_str "1RB1LB_1LC---_1LD0LC_0LE0LA_1RF1LF_0RG0RG_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_1RD0RC_0RE0RA_1LF1RF_0LG0LG_1RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7302_08 : ~halts (TM_from_str "1RB1LB_1LC---_1LD0LD_0LE0LA_1RF1LE_1RG0LG_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_1RD0RD_0RE0RA_1LF1RE_1LG0RG_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=111111 d1a=11111 *)
Lemma sbc7_7302_09 : ~halts (TM_from_str "1RB1LB_1LC---_1LE1LD_0RA0RF_1RD0LG_0LD1RE_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_1RE1RD_0LA0LF_1LD0RG_0RD1LE_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=111111 d1a=11111 *)
Lemma sbc7_7302_10 : ~halts (TM_from_str "1RB1LB_1LC---_1LE1LD_0RA0RF_1RD0LG_1RB1RE_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_1RE1RD_0LA0LF_1LD0RG_1LB1LE_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_7302_11 : ~halts (TM_from_str "1RB1LB_1LC---_1LF0RD_1RC0RE_1RF1RD_1LG0LA_0RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7302_12 : ~halts (TM_from_str "1RB1LB_1LC---_1LF1RD_0LA0RE_0RC0RG_0LD0LF_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_1RF1LD_0RA0LE_0LC0LG_0RD0RF_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7302_13 : ~halts (TM_from_str "1RB1LB_1LC---_1LF1RD_0LA0RE_0RC0RG_0LD0LF_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_1RF1LD_0RA0LE_0LC0LG_0RD0RF_1RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7302_14 : ~halts (TM_from_str "1RB1LB_1LC---_1LF1RD_0LA0RE_0RC0RG_0LD0LF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_1RF1LD_0RA0LE_0LC0LG_0RD0RF_1RC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.
