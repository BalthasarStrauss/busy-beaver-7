(* SBC7_3582.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3582) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3582_00 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LC0LD_1LA1RC_1LD1RF_0LF0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1RC0RD_1RA1LC_1RD1LF_0RF0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_3582_01 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LC0LD_1LE0RG_1RF1RE_0RD1RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_3582_02 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LC0LD_1LE0RG_1RF1RE_0RD1RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_3582_03 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LC1RD_0RE0RC_1LF0RA_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1RC1LD_0LE0LC_1RF0LA_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_3582_04 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LC1RD_1LA0RC_1LF0RA_1LA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1RC1LD_1RA0LC_1RF0LA_1RA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=111110 d1a=1 *)
Lemma sbc7_3582_05 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD0LB_0LE1LF_1RD0RA_1LG0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1RD0RB_0RE1RF_1LD0LA_1RG0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [1;1;1;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001100 d1a=- *)
Lemma sbc7_3582_06 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD0LC_1LA1RF_0LB0RF_1RC0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1RD0RC_1RA1LF_0RB0LF_1LC0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;1;0;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3582_07 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD0LC_1RB1RF_1LC1RG_---1LA_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1RD0RC_1LB1LF_1RC1LG_---1RA_0RG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110101 d1=111101 d1a=111 *)
Lemma sbc7_3582_08 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD1LB_0LE0LF_1RD0RA_1LG0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1RD1RB_0RE0RF_1LD0LA_1RG0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;1;1;1;0;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3582_09 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD1LB_0LE1LF_1RD0RA_1LG0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1RD1RB_0RE1RF_1LD0LA_1RG0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3582_10 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD1LB_0LE1LF_1RD0RA_1LG1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1RD1RB_0RE1RF_1LD0LA_1RG1LC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_3582_11 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD1LC_0RA---_1LF1RG_1LA0LF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1RD1RC_0LA---_1RF1LG_1RA0RF_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3582_12 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD1LC_1LA---_0LG0RF_1RB1LA_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1RD1RC_1RA---_0RG0LF_1LB1RA_0LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3582_13 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD1LC_1LA---_0LG0RF_1RB1LF_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1RD1RC_1RA---_0RG0LF_1LB1RF_0LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111100 d1=111110 d1a=- *)
Lemma sbc7_3582_14 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD1LC_1LA0RA_0LB0RF_---1RG_1LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1RD1RC_1RA0LA_0RB0LF_---1LG_1RG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
