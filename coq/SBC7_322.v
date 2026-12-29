(* SBC7_322.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 322) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_322_00 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE0RA_0RG1LF_1RF1LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE0LA_0LG1RF_1LF1RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_322_01 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE0RA_1LA1LF_1LG0LB_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE0LA_1RA1RF_1RG0RB_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_322_02 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE0RA_1LB1LF_1LG0LB_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE0LA_1RB1RF_1RG0RB_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_322_03 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB---_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB---_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_322_04 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB---_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB---_1RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_322_05 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB---_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB---_1RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_322_06 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB---_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB---_1RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_322_07 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB---_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB---_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_322_08 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB0LG_0RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB0RG_0LC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_322_09 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB0LG_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB0RG_1LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_322_10 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB0RB_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB0LB_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_322_11 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB0RC_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB0LC_1RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_322_12 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB0RC_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB0LC_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_322_13 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB0RD_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB0LD_1LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_322_14 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB0RE_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB0LE_1LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
