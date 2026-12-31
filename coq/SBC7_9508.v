(* SBC7_9508.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9508) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_9508_00 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RB1RC_1LE0RG_1LF0LA_1LA0LC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0LB1LC_1RE0LG_1RF0RA_1RA0RC_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_9508_01 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RB1RC_1LE0RG_1LF0LA_1LA0RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0LB1LC_1RE0LG_1RF0RA_1RA0LD_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_9508_02 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RB1RC_1LE0RG_1LF0LA_1LA1LC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0LB1LC_1RE0LG_1RF0RA_1RA1RC_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_9508_03 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_0RE0RA_1RF0RA_0LC0LG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_0LE0LA_1LF0LA_0RC0RG_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9508_04 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1RB0RD_0RE0LF_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1LB0LD_0LE0RF_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9508_05 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1RB0RD_0RF---_1LG0LF_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1LB0LD_0LF---_1RG0RF_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9508_06 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1RB0RD_1RE0LF_---1LG_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1LB0LD_1LE0RF_---1RG_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111011 d1=111111 d1a=101 *)
Lemma sbc7_9508_07 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1LB_0RE1LD_1LG0RF_0RG1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1RB_0LE1RD_1RG0LF_0LG1LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111011 d1=111111 d1a=101 *)
Lemma sbc7_9508_08 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1LB_0RE1LD_1LG0RF_1LA1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1RB_0LE1RD_1RG0LF_1RA1LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=1101 *)
Lemma sbc7_9508_09 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1LB_0RE1LD_1LG0RF_1LF1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1RB_0LE1RD_1RG0LF_1RF1LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=01 *)
Lemma sbc7_9508_10 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1LB_0RE1RA_1LG0RF_0RG1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1RB_0LE1LA_1RG0LF_0LG1LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=01 *)
Lemma sbc7_9508_11 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1LB_0RE1RA_1LG0RF_1LA1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1RB_0LE1LA_1RG0LF_1RA1LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111111 d1a=11101 *)
Lemma sbc7_9508_12 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1LB_0RE1RA_1LG0RF_1LF1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1RB_0LE1LA_1RG0LF_1RF1LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_9508_13 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1LB_1RC1RA_1LF0RF_0LC0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1RB_1LC1LA_1RF0LF_0RC0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_9508_14 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1LC_1RE1RB_0LC0LF_1LG0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1RC_1LE1LB_0RC0RF_1RG0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
