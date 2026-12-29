(* SBC7_2846.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2846) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2846_00 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1RF_1LB1LE_1RF---_0LF0RB_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1LF_1RB1RE_1LF---_0RF0LB_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001000 d1=101000 d1a=1 *)
Lemma sbc7_2846_01 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LD0RA_0LE0LA_1LB1LF_0RG1RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1RD0LA_0RE0RA_1RB1RF_0LG1LA_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;0;0;0] [1;0;1;0;0;0] [1;1;0;1;1;0] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2846_02 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LD1RE_0LA1LD_1RG0RF_---0RC_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2846_03 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LD1RE_0LA1LD_1RG0RF_---0RC_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_2846_04 : ~halts (TM_from_str "1RB0LD_1RC0LG_1RD1LA_1LE0RC_0LB0LF_1LF1LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RG_1LD1RA_1RE0LC_0RB0RF_1RF1RD_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2846_05 : ~halts (TM_from_str "1RB0LD_1RC0LG_1RD1RA_1RE1LF_0LD---_0LG0RB_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2846_06 : ~halts (TM_from_str "1RB0LD_1RC0LG_1RD1RA_1RE1LF_1LC---_0LG0RB_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110001 d1=111111 d1a=11111 *)
Lemma sbc7_2846_07 : ~halts (TM_from_str "1RB0LD_1RC0LG_1RD1RG_1LE1RF_1LC1LF_1RA1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2846_08 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LA0RF_1LG1RE_1LF---_0LD1LD_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RA0LF_1RG1LE_1RF---_0RD1RD_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2846_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD0RA_1LE1LD_0LF0LB_0LG0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD0LA_1RE1RD_0RF0RB_0RG0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2846_10 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD0RA_1LE1LD_0LF0LB_0LG0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD0LA_1RE1RD_0RF0RB_0RG0LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2846_11 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD0RA_1LE1LD_0LF0LB_0LG1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD0LA_1RE1RD_0RF0RB_0RG1LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2846_12 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD0RA_1LE1LD_0LF0LB_0LG1RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD0LA_1RE1RD_0RF0RB_0RG1LA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2846_13 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD0RA_1LE1LD_0LF0LB_0LG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD0LA_1RE1RD_0RF0RB_0RG1LA_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2846_14 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD0RA_1LE1LD_0LF0LB_0LG1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD0LA_1RE1RD_0RF0RB_0RG1LB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
