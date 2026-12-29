(* SBC7_5625.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5625) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5625_00 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LB_1RB0LF_0RA0RD_1LG0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RB_1LB0RF_0LA0LD_1RG0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5625_01 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LB_1RB0LF_0RA0RD_1LG0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RB_1LB0RF_0LA0LD_1RG0LD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5625_02 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LB_1RB0LF_0RA0RD_1LG1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RB_1LB0RF_0LA0LD_1RG1RE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5625_03 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LB_1RB0LF_0RA0RD_1LG1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RB_1LB0RF_0LA0LD_1RG1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5625_04 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LB_1RB0LF_0RA1LE_1LG0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RB_1LB0RF_0LA1RE_1RG0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5625_05 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LB_1RB0LF_0RA1LE_1LG0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RB_1LB0RF_0LA1RE_1RG0LD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5625_06 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LB_1RB0LF_0RA1LE_1LG1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RB_1LB0RF_0LA1RE_1RG1RE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5625_07 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LB_1RB0LF_0RA1LE_1LG1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RB_1LB0RF_0LA1RE_1RG1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5625_08 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LC_1RA0RE_0RG1LF_0LG---_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RC_1LA0LE_0LG1RF_0RG---_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_5625_09 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LC_1RB0LE_1LC1LF_0RG---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RC_1LB0RE_1RC1RF_0LG---_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_5625_10 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LC_1RB0LE_1LC1RF_0LA1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RC_1LB0RE_1RC1LF_0RA1LG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_5625_11 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0RD_1LA0LB_1RG0RF_---1RE_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5625_12 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD1LB_1RB0LF_0RG1RD_0LB1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD1RB_1LB0RF_0LG1LD_0RB1LG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_5625_13 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD1LD_1LA0LF_1RA1LA_0LG0LB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD1RD_1RA0RF_1LA1RA_0RG0RB_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_5625_14 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD1LD_1LA0LF_1RA1LA_1LG0LB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD1RD_1RA0RF_1LA1RA_1RG0RB_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.
