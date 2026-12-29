(* SBC7_4902.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4902) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4902_00 : ~halts (TM_from_str "1RB0RA_1RC1LC_1LD1RG_1RA1LE_1RF1RF_0RA0LB_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4902_01 : ~halts (TM_from_str "1RB0RA_1RC1LC_1LD1RG_1RA1RE_1RF1LE_0RA0LB_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_4902_02 : ~halts (TM_from_str "1RB0RA_1RC1LD_1LD0LC_1LF0RE_0LC0RE_1RA1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RD_1RD0RC_1RF0LE_0RC0LE_1LA1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_4902_03 : ~halts (TM_from_str "1RB0RA_1RC1LD_1LD0LE_0LE0RD_1LF0LE_1LG---_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RD_1RD0RE_0RE0LD_1RF0RE_1RG---_1LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_4902_04 : ~halts (TM_from_str "1RB0RA_1RC1LD_1LD0RB_0LE0RD_1LF0LE_1LG---_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RD_1RD0LB_0RE0LD_1RF0RE_1RG---_1LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_4902_05 : ~halts (TM_from_str "1RB0RA_1RC1LE_1LD0LC_1LF0RE_0LC0RE_1RA1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RE_1RD0RC_1RF0LE_0RC0LE_1LA1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_4902_06 : ~halts (TM_from_str "1RB0RA_1RC1LE_1LD0LC_1LF1RB_0LC0RE_1RA1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RE_1RD0RC_1RF1LB_0RC0LE_1LA1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_4902_07 : ~halts (TM_from_str "1RB0RA_1RC1LE_1LD1RG_1LE0LD_1LA1RF_0RA0LF_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4902_08 : ~halts (TM_from_str "1RB0RA_1RC1LF_0RD1LA_1LE1RC_0LB---_0LG0RD_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RF_0LD1RA_1RE1LC_0RB---_0RG0LD_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4902_09 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD0RB_---0LE_1LF1LE_1RC0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RF_1RD0LB_---0RE_1RF1RE_1LC0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001100 d1a=- *)
Lemma sbc7_4902_10 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD0RE_1RA0LE_0RD0LF_1LA0LG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;1;0;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4902_11 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD1RG_1LE0LD_1RB0LF_---0LA_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RF_1RD1LG_1RE0RD_1LB0RF_---0RA_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4902_12 : ~halts (TM_from_str "1RB0RA_1RC1LF_1RD0LG_1LE0LA_0RC0LB_0LB1RE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4902_13 : ~halts (TM_from_str "1RB0RA_1RC1LG_0RD---_1LE0RE_1RF1RF_1RA0LB_1LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4902_14 : ~halts (TM_from_str "1RB0RA_1RC1LG_0RD---_1RE0RC_1LF0LA_0LB0RG_0LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
