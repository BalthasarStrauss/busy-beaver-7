(* SBC7_2936.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2936) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_2936_00 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RF_1RC1LE_1LG1LD_---1RA_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0LF_1LC1RE_1RG1RD_---1LA_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_2936_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RF_1RC1LE_1LG1LD_---1RA_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0LF_1LC1RE_1RG1RD_---1LA_1LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_2936_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RG_0RE0LE_0LC1LA_0LA---_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_2936_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RG_0RE0LE_0LC1LA_0LA---_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_2936_04 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1LA_0LE0RA_1LA1LE_1RB0RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1RA_0RE0LA_1RA1RE_1LB0LG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_2936_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1LG_0LE0RA_1LA1LE_1RB0RC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1RG_0RE0LA_1RA1RE_1LB0LC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_2936_06 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1LG_0LE0RA_1LA1LE_1RB0RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1RG_0RE0LA_1RA1RE_1LB0LC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_2936_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1LG_0LE1LE_1LA0LC_1LF1RB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1RG_0RE1RE_1RA0RC_1RF1LB_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_2936_08 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1LG_0LE1LE_1LA0LC_1RB1RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1RG_0RE1RE_1RA0RC_1LB1LB_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_2936_09 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1LG_0LE1LE_1LA0LC_1RB1RB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1RG_0RE1RE_1RA0RC_1LB1LB_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_2936_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1LG_0LE1LE_1LA1LC_1LF1RB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1RG_0RE1RE_1RA1RC_1RF1LB_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_2936_11 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1LG_0LE1LE_1LA1LC_1RB1RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1RG_0RE1RE_1RA1RC_1LB1LB_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_2936_12 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1LG_0LE1LE_1LA1LC_1RB1RB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1RG_0RE1RE_1RA1RC_1LB1LB_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_2936_13 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RB_0LE0RA_1LA1LE_0RA1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LB_0RE0LA_1RA1RE_0LA1LG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_2936_14 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RB_0LE1LE_1RG1LA_0RA0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LB_0RE1RE_1LG1RA_0LA0RA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.
