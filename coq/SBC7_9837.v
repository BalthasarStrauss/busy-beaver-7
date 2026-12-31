(* SBC7_9837.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9837) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9837_00 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RE_1LB1LC_1LA0LG_0LB1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0LE_1RB1RC_1RA0RG_0RB1RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9837_01 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RE_1LB1LG_1LA0LA_0LB1LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0LE_1RB1RG_1RA0RA_0RB1RD_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_9837_02 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RG_1LB1RA_0LA---_0LG1RG_0RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_9837_03 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RG_1LB1RA_0LA---_1LD1RG_0RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_9837_04 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RG_1LB1RA_0LA0LB_0LE1RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_9837_05 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RG_1LB1RA_0LA0LB_0LE1RF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_9837_06 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RG_1LB1RA_0LA1LB_0LB0LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_9837_07 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RG_1LB1RA_0LA1LB_0LB0LD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9837_08 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD1LA_1LB0RF_1LC0LB_1RD1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD1RA_1RB0LF_1RC0RB_1LD1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_9837_09 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD1LC_1LB0RB_1LA1RE_0RF0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD1RC_1RB0LB_1RA1LE_0LF0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_9837_10 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD1LC_1LB0RB_1LF---_0LG0RA_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD1RC_1RB0LB_1RF---_0RG0LA_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_9837_11 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD1LC_1LB0RB_1LF---_0LG0RA_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD1RC_1RB0LB_1RF---_0RG0LA_0RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_9837_12 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD1LC_1LB0RB_1LF---_1RA0LG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD1RC_1RB0LB_1RF---_1LA0RG_0RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_9837_13 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD1RD_0RE1RA_1LF1RG_0LA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9837_14 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD1RG_1LB1LE_1LF1RE_0LA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
