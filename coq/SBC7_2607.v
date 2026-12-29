(* SBC7_2607.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2607) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2607_00 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0RF_0LE1RG_0RF1LC_0LA1LB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD0LF_0RE1LG_0LF1RC_0RA1RB_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2607_01 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0RG_0RE1LE_1RC1LF_1RA0RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2607_02 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0RG_1RA1LE_1RC1LF_1RA0RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2607_03 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD1RB_0LE1LB_1RA1LF_0LA0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD1LB_0RE1RB_1LA1RF_0RA0RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2607_04 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD1RC_0LE1LA_1LF0RF_1RE1LB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD1LC_0RE1RA_1RF0LF_1LE1RB_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_2607_05 : ~halts (TM_from_str "1RB0LD_0RC0LG_1RD0LA_1LE0LG_0RB1LF_1LA---_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_1LD0RA_1RE0RG_0LB1RF_1RA---_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2607_06 : ~halts (TM_from_str "1RB0LD_0RC0LG_1RD0LB_0RE1LF_1LF1RA_0LA0RB_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2607_07 : ~halts (TM_from_str "1RB0LD_0RC0LG_1RD0LB_0RE1RF_1LF1RA_0LA0RB_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2607_08 : ~halts (TM_from_str "1RB0LD_0RC0LG_1RD0RG_0LE1LE_1RC1LF_1RA0RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2607_09 : ~halts (TM_from_str "1RB0LD_0RC0LG_1RD1RD_0RE1LF_1LF1RA_0LA0RB_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_2607_10 : ~halts (TM_from_str "1RB0LD_0RC0RA_0LD1RC_1LE1LF_0LA1LE_0RB0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LA_0RD1LC_1RE1RF_0RA1RE_0LB0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_2607_11 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RA_1LE---_0LF0LF_1LG0RA_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD0LA_1RE---_0RF0RF_1RG0LA_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_2607_12 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RA_1LE---_0LF0LF_1LG0RB_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD0LA_1RE---_0RF0RF_1RG0LB_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_2607_13 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RA_1LE---_0LF0LF_1LG0RB_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD0LA_1RE---_0RF0RF_1RG0LB_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_2607_14 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RA_1LE---_0LF0LF_1LG1LB_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD0LA_1RE---_0RF0RF_1RG1RB_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
