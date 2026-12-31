(* SBC7_12080.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12080) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12080_00 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RA0LD_1RE0RF_0LB0RC_1RG---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12080_01 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RA1RD_1LB1LB_0LD0LG_1LD0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_0LA1LD_1RB1RB_0RD0RG_1RD0LA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12080_02 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RA1RD_1LB1LB_0LD1LG_1LD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_0LA1LD_1RB1RB_0RD1RG_1RD0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12080_03 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RA1RD_1RE1LB_0LD0LG_1LD0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_0LA1LD_1LE1RB_0RD0RG_1RD0LA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12080_04 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RA1RD_1RE1LB_0LD1LG_1LD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_0LA1LD_1LE1RB_0RD1RG_1RD0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12080_05 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RB1LD_1LC0RA_1LF---_1RD0LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_0LB1RD_1RC0LA_1RF---_1LD0RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12080_06 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RB1LD_1LC0RA_1LF---_1RD0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_0LB1RD_1RC0LA_1RF---_1LD0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12080_07 : ~halts (TM_from_str "1RB1RF_1LC1LE_1LA1LD_1RE0LC_1RG1RA_0RE1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12080_08 : ~halts (TM_from_str "1RB1RF_1LC1LE_1LD1LC_1RE1LE_0LG0RA_---0RA_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1RD1RC_1LE1RE_0RG0LA_---0LA_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12080_09 : ~halts (TM_from_str "1RB1RF_1LC1LE_1LG1RD_0RF1LB_0LD1LG_1LD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1RG1LD_0LF1RB_0RD1RG_1RD0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12080_10 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RB0LD_1LB1LG_0LC1RF_0LF0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LB0RD_1RB1RG_0RC1LF_0RF0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_12080_11 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RB0LD_1LB1LG_0LC1RF_0LF0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LB0RD_1RB1RG_0RC1LF_0RF0LA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_12080_12 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RB0LD_1LB1LG_0LC1RF_0LF0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LB0RD_1RB1RG_0RC1LF_0RF0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12080_13 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RB1LD_1LC0RA_---1LF_1RD0LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LB1RD_1RC0LA_---1RF_1LD0RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12080_14 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RB1RD_0RF1LB_0LD1LG_1LD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LB1LD_0LF1RB_0RD1RG_1RD0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
