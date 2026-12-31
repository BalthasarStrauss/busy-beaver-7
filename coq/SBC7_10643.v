(* SBC7_10643.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10643) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10643_00 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD1RG_0LE---_1RG1LF_0LB0RA_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD1LG_0RE---_1LG1RF_0RB0LA_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10643_01 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD1RG_0LE---_1RG1LF_0LB0RA_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD1LG_0RE---_1LG1RF_0RB0LA_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10643_02 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD1RG_0LE---_1RG1LF_0LB0RA_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD1LG_0RE---_1LG1RF_0RB0LA_0LC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10643_03 : ~halts (TM_from_str "1RB1RB_0RC0LD_1RD0RC_1RE1LE_1LF1RG_1RC1LA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10643_04 : ~halts (TM_from_str "1RB1RB_0RC0LD_1RD0RG_1LE1RB_0LF0LE_1RG1LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100111 d1=111101 d1a=1111 *)
Lemma sbc7_10643_05 : ~halts (TM_from_str "1RB1RB_0RC0LD_1RD1LE_1LE0RG_0LG1LF_1LC---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1LD1RE_1RE0LG_0RG1RF_1RC---_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;0;1] [1;0;1;0;1;0] [1;1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_10643_06 : ~halts (TM_from_str "1RB1RB_0RC0LD_1RD1RG_1LE0RB_0LA0LF_0LD1LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10643_07 : ~halts (TM_from_str "1RB1RB_0RC0LE_0LD0RG_1RE0LE_0RF1RC_1LC0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10643_08 : ~halts (TM_from_str "1RB1RB_0RC0LE_0LD0RG_1RE0LE_0RF1RC_1LC1LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_10643_09 : ~halts (TM_from_str "1RB1RB_0RC0LE_0LD0RG_1RE1LA_0RF0LE_1LC1RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10643_10 : ~halts (TM_from_str "1RB1RB_0RC0LE_0LD1RG_1RE1LA_0RF0LE_1LC1RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_10643_11 : ~halts (TM_from_str "1RB1RB_0RC0LE_0RD0RA_1LA1LG_0LB1LF_1LE1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RE_0LD0LA_1RA1RG_0RB1RF_1RE1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_10643_12 : ~halts (TM_from_str "1RB1RB_0RC0LE_0RD0RA_1LA1RE_0LB1LF_1LE1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RE_0LD0LA_1RA1LE_0RB1RF_1RE1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10643_13 : ~halts (TM_from_str "1RB1RB_0RC0LE_0RD1RG_1LE0RG_0LE1LF_0LA0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_10643_14 : ~halts (TM_from_str "1RB1RB_0RC0LE_1LD0RA_0RB---_1LF1RA_0LG0LB_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RE_1RD0LA_0LB---_1RF1LA_0RG0RB_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
