(* SBC7_11883.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11883) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11883_00 : ~halts (TM_from_str "1RB1RF_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0LG---_1RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0RG---_1LC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11883_01 : ~halts (TM_from_str "1RB1RF_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0LG---_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0RG---_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_11883_02 : ~halts (TM_from_str "1RB1RF_0LC0LF_0LE1LD_1LE---_1RF1LB_0RA0RG_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RF_0RE1RD_1RE---_1LF1RB_0LA0LG_1RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1101 d1a=- *)
Lemma sbc7_11883_03 : ~halts (TM_from_str "1RB1RF_0LC0LF_1LD1LC_1RE0RG_---0RA_0RA0RD_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RF_1RD1RC_1LE0LG_---0LA_0LA0LD_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_11883_04 : ~halts (TM_from_str "1RB1RF_0LC0LF_1LF0RD_1LE1LB_0RA---_1LG1RC_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RF_1RF0LD_1RE1RB_0LA---_1RG1LC_1RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=1011 *)
Lemma sbc7_11883_05 : ~halts (TM_from_str "1RB1RF_0LC0LF_1RD0RB_1RE0LA_1LB0RG_0RA1LE_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11883_06 : ~halts (TM_from_str "1RB1RF_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RA0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11883_07 : ~halts (TM_from_str "1RB1RF_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RA1LG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11883_08 : ~halts (TM_from_str "1RB1RF_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RA1LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11883_09 : ~halts (TM_from_str "1RB1RF_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RA1LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11883_10 : ~halts (TM_from_str "1RB1RF_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RG0LF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11883_11 : ~halts (TM_from_str "1RB1RF_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RG1LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11883_12 : ~halts (TM_from_str "1RB1RF_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RG1RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=1011 *)
Lemma sbc7_11883_13 : ~halts (TM_from_str "1RB1RF_0LC0LF_1RD1RD_1RE0LA_1LB0RG_0RA1LE_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11883_14 : ~halts (TM_from_str "1RB1RF_0LC0LF_1RE0RD_0LC---_1LA0RG_1RG1LB_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.
