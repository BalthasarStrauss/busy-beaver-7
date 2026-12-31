(* SBC7_11659.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11659) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11659_00 : ~halts (TM_from_str "1RB1RE_0RC0RC_1LD0RG_1LA0RE_---0LF_0LD1LC_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LC_1RD0LG_1RA0LE_---0RF_0RD1RC_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11659_01 : ~halts (TM_from_str "1RB1RE_0RC0RC_1LD0RG_1LA0RE_---0LF_0LD1LC_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LC_1RD0LG_1RA0LE_---0RF_0RD1RC_1RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11659_02 : ~halts (TM_from_str "1RB1RE_0RC0RC_1LD0RG_1LA0RE_---0LF_0LD1LC_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LC_1RD0LG_1RA0LE_---0RF_0RD1RC_1RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11659_03 : ~halts (TM_from_str "1RB1RE_0RC0RC_1LD0RG_1LA0RE_---0LF_0LD1LC_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LC_1RD0LG_1RA0LE_---0RF_0RD1RC_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11659_04 : ~halts (TM_from_str "1RB1RE_0RC0RC_1LD0RG_1LA1LF_1LC0LD_0LE---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LC_1RD0LG_1RA1RF_1RC0RD_0RE---_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11659_05 : ~halts (TM_from_str "1RB1RE_0RC0RC_1LD0RG_1LA1LF_1LC0LD_0LE---_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LC_1RD0LG_1RA1RF_1RC0RD_0RE---_1RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11659_06 : ~halts (TM_from_str "1RB1RE_0RC0RC_1LD1RA_0LE1LG_0LF0LD_1LB0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LC_1RD1LA_0RE1RG_0RF0RD_1RB0LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11659_07 : ~halts (TM_from_str "1RB1RE_0RC0RC_1LD1RA_0LE1LG_0LF0LD_1LB1LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LC_1RD1LA_0RE1RG_0RF0RD_1RB1RB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11659_08 : ~halts (TM_from_str "1RB1RE_0RC0RC_1LD1RA_0LE1LG_0LF0LD_1RA1LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LC_1RD1LA_0RE1RG_0RF0RD_1LA1RB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11659_09 : ~halts (TM_from_str "1RB1RE_0RC0RC_1LD1RA_0LE1LG_0LF0LD_1RE1LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LC_1RD1LA_0RE1RG_0RF0RD_1LE1RB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_11659_10 : ~halts (TM_from_str "1RB1RE_0RC0RC_1LD1RA_1LE1LF_1RD0LD_1LG1LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LC_1RD1LA_1RE1RF_1LD0RD_1RG1RA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11659_11 : ~halts (TM_from_str "1RB1RE_0RC0RC_1LD1RG_1LA0RE_---0LF_0LD1LC_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LC_1RD1LG_1RA0LE_---0RF_0RD1RC_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11659_12 : ~halts (TM_from_str "1RB1RE_0RC0RC_1RD0LF_1RE0RG_1LC0RA_0LA0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11659_13 : ~halts (TM_from_str "1RB1RE_0RC0RC_1RD0LF_1RE0RG_1LC0RA_0LA1LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11659_14 : ~halts (TM_from_str "1RB1RE_0RC0RC_1RD0LF_1RE0RG_1LC0RC_0LA1LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
