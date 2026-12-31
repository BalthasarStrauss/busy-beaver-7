(* SBC7_11595.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11595) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11595_00 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0LG_0LE0RD_1RG1LF_0LB0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0RG_0RE0LD_1LG1RF_0RB0LD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11595_01 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0LG_0LE1RG_1RG1LF_0LB0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0RG_0RE1LG_1LG1RF_0RB0LD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_11595_02 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RA_0LE0LC_0LG0LF_1LC---_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LA_0RE0RC_0RG0RF_1RC---_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_11595_03 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RA_0LE0LC_0LG0LF_1LC---_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LA_0RE0RC_0RG0RF_1RC---_0LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_11595_04 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RA_0LE0LC_0LG0LF_1LC---_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LA_0RE0RC_0RG0RF_1RC---_1LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_11595_05 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RA_0LE0LC_0LG0LF_1LC---_1RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LA_0RE0RC_0RG0RF_1RC---_1LG1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_11595_06 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RA_0LE0LC_0RG0LF_1LC1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LA_0RE0RC_0LG0RF_1RC1RC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_11595_07 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RA_0LE0LC_1LG0LF_1LC---_1RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LA_0RE0RC_1RG0RF_1RC---_1LD1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_11595_08 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LG1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RG1RC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_11595_09 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LG1LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RG1RC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_11595_10 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RA_0LE0LC_1RG0LF_1LC1LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LA_0RE0RC_1LG0RF_1RC1RC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11595_11 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RD_0LA0LG_0LE1LF_0LB0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LD_0RA0RG_0RE1RF_0RB0LC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11595_12 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RD_0LA0LG_0LE1LF_0LB1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LD_0RA0RG_0RE1RF_0RB1RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11595_13 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RD_0LA0RA_0LE1LF_0LG---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LD_0RA0LA_0RE1RF_0RG---_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11595_14 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RD_0LA0RA_0LF---_0LG1LF_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LD_0RA0LA_0RF---_0RG1RF_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
