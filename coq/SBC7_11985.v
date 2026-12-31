(* SBC7_11985.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11985) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11985_00 : ~halts (TM_from_str "1RB1RF_1LC---_0LE0RD_0RF1LE_1RD1LC_0LC1RG_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11985_01 : ~halts (TM_from_str "1RB1RF_1LC---_0LE0RD_1RE0RC_1LF1LG_1RG0RA_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=111011 d1=111111 d1a=11 *)
Lemma sbc7_11985_02 : ~halts (TM_from_str "1RB1RF_1LC---_0LF0LD_1RE1LC_0RC1RB_1RG1RD_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C A G (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_11985_03 : ~halts (TM_from_str "1RB1RF_1LC---_0LF1RD_1LA1RE_0RF0RB_1LG0RC_1RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_11985_04 : ~halts (TM_from_str "1RB1RF_1LC---_0RA1RD_0RG1RE_0LF0LD_1RC1LE_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F C F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11985_05 : ~halts (TM_from_str "1RB1RF_1LC---_0RA1RD_1RC1LE_0LD1RF_0RG0LD_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11985_06 : ~halts (TM_from_str "1RB1RF_1LC---_0RE1LD_1LC0RA_1LF1LE_1RD0LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0LE1RD_1RC0LA_1RF1RE_1LD0RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11985_07 : ~halts (TM_from_str "1RB1RF_1LC---_0RE1LD_1LC0RA_1LF1LE_1RD0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0LE1RD_1RC0LA_1RF1RE_1LD0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_11985_08 : ~halts (TM_from_str "1RB1RF_1LC---_1LD1LC_1RE0LG_0RA0RA_1RG0RD_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_11985_09 : ~halts (TM_from_str "1RB1RF_1LC---_1LD1LC_1RE0LG_0RF0RA_1RG0RD_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11985_10 : ~halts (TM_from_str "1RB1RF_1LC---_1LF0RD_1LE1LD_1LC0RA_1RE0LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1RF0LD_1RE1RD_1RC0LA_1LE0RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11985_11 : ~halts (TM_from_str "1RB1RF_1LC---_1LF0RD_1LE1LD_1LC0RA_1RE0LG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1RF0LD_1RE1RD_1RC0LA_1LE0RG_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_11985_12 : ~halts (TM_from_str "1RB1RF_1LC---_1LF0RD_1RG1RE_1LD1LF_1LE0LC_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1RF0LD_1LG1LE_1RD1RF_1RE0RC_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_11985_13 : ~halts (TM_from_str "1RB1RF_1LC---_1LF0RD_1RG1RE_1LD1LF_1LE0LC_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1RF0LD_1LG1LE_1RD1RF_1RE0RC_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_11985_14 : ~halts (TM_from_str "1RB1RF_1LC---_1LF0RD_1RG1RE_1LD1LF_1LE0LC_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1RF0LD_1LG1LE_1RD1RF_1RE0RC_1LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
