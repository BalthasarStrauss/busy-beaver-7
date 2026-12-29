(* SBC7_2595.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2595) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2595_00 : ~halts (TM_from_str "1RB0LD_0RC0LD_1LA---_1RE1LB_1LF1RG_1RE1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2595_01 : ~halts (TM_from_str "1RB0LD_0RC0LD_1LA0RC_1LF0RE_1RC0LD_1LE0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RD_1RA0LC_1RF0LE_1LC0RD_1RE0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2595_02 : ~halts (TM_from_str "1RB0LD_0RC0LD_1LD0LB_1LE1LG_1RF0RE_1LA1RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RD_1RD0RB_1RE1RG_1LF0LE_1RA1LE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2595_03 : ~halts (TM_from_str "1RB0LD_0RC0LD_1LD1LA_0LE0RA_0RG1LF_0LA---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RD_1RD1RA_0RE0LA_0LG1RF_0RA---_1RE1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2595_04 : ~halts (TM_from_str "1RB0LD_0RC0LD_1LD1LA_0LE0RA_1LG1LF_0LB---_0RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RD_1RD1RA_0RE0LA_1RG1RF_0RB---_0LG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2595_05 : ~halts (TM_from_str "1RB0LD_0RC0LD_1LD1LA_0LE0RE_1RB1LF_0LB1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RD_1RD1RA_0RE0LE_1LB1RF_0RB1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2595_06 : ~halts (TM_from_str "1RB0LD_0RC0LD_1LD1LE_0LE0RE_1RB1LF_0LB1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RD_1RD1RE_0RE0LE_1LB1RF_0RB1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2595_07 : ~halts (TM_from_str "1RB0LD_0RC0LD_1LD1LG_0LE0RE_1RB1LF_0LB1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RD_1RD1RG_0RE0LE_1LB1RF_0RB1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2595_08 : ~halts (TM_from_str "1RB0LD_0RC0LD_1LD1RB_0LE0RA_0RG1LF_0LA---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RD_1RD1LB_0RE0LA_0LG1RF_0RA---_1RE1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2595_09 : ~halts (TM_from_str "1RB0LD_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB---_0RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB---_0LG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2595_10 : ~halts (TM_from_str "1RB0LD_0RC0LD_1LD1RB_0LE0RA_1RB1LF_0LB1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RD_1RD1LB_0RE0LA_1LB1RF_0RB1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2595_11 : ~halts (TM_from_str "1RB0LD_0RC0LD_1LD1RB_0LE0RE_1RB1LF_0LB1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RD_1RD1LB_0RE0LE_1LB1RF_0RB1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2595_12 : ~halts (TM_from_str "1RB0LD_0RC0LD_1LD1RF_0LE0LD_1RB0LB_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2595_13 : ~halts (TM_from_str "1RB0LD_0RC0LD_1LD1RF_0LE1RA_1RB0LB_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2595_14 : ~halts (TM_from_str "1RB0LD_0RC0LD_1LD1RF_0LE1RE_1RB0LB_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
