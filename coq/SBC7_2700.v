(* SBC7_2700.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2700) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2700_00 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1RB_0LE0RE_1RB1LF_0LB1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD1LB_0RE0LE_1LB1RF_0RB1RD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2700_01 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1RB_0LE0RE_1RB1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD1LB_0RE0LE_1LB1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2700_02 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1RE_0LE0RF_1RB1RC_0RB0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_2700_03 : ~halts (TM_from_str "1RB0LD_1LB0LC_0RD1RC_1LE1RF_1LA0LE_0LF0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB0RC_0LD1LC_1RE1LF_1RA0RE_0RF0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=0111 *)
Lemma sbc7_2700_04 : ~halts (TM_from_str "1RB0LD_1LB0LC_0RD1RC_1LE1RF_1LA0LG_0LF0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB0RC_0LD1LC_1RE1LF_1RA0RG_0RF0LA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2700_05 : ~halts (TM_from_str "1RB0LD_1LB0LC_1LD0RE_1LE1RG_1RF0LC_1LA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB0RC_1RD0LE_1RE1LG_1LF0RC_1RA0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_2700_06 : ~halts (TM_from_str "1RB0LD_1LB0LC_1LD1RD_1RE0RG_0RF0LA_0RA---_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2700_07 : ~halts (TM_from_str "1RB0LD_1LB0LC_1LD1RG_1LE0LF_1LF0RC_0LG---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB0RC_1RD1LG_1RE0RF_1RF0LC_0RG---_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2700_08 : ~halts (TM_from_str "1RB0LD_1LB0LC_1RD0LA_0RE---_0LA1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2700_09 : ~halts (TM_from_str "1RB0LD_1LB0LC_1RD0LA_0RE---_0LA1RF_0RG0LC_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2700_10 : ~halts (TM_from_str "1RB0LD_1LB0LC_1RD0LA_0RE---_0LA1RF_0RG1RA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2700_11 : ~halts (TM_from_str "1RB0LD_1LB0LC_1RD0LA_0RE---_0LA1RF_0RG1RD_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2700_12 : ~halts (TM_from_str "1RB0LD_1LB0LC_1RD0LA_0RE---_0LA1RF_0RG1RG_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2700_13 : ~halts (TM_from_str "1RB0LD_1LB0LC_1RD0LA_0RE---_1LG1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2700_14 : ~halts (TM_from_str "1RB0LD_1LB0LC_1RD0LA_0RE---_1LG1RF_0RG0LC_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
