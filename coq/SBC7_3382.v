(* SBC7_3382.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3382) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3382_00 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LC_1LA0RF_0LB0LG_1LE1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RC_1RA0LF_0RB0RG_1RE1LB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3382_01 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LC_1LA0RF_0LB0LG_1LE1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RC_1RA0LF_0RB0RG_1RE1LB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3382_02 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LC_1LA0RF_0LB0LG_1LE1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RC_1RA0LF_0RB0RG_1RE1LB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3382_03 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LC_1LA0RF_0LB0LG_1LE1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RC_1RA0LF_0RB0RG_1RE1LB_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3382_04 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LC_1LA0RF_0LB1LG_1LE1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RC_1RA0LF_0RB1RG_1RE1LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3382_05 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LC_1LA0RF_0LB1LG_1LE1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RC_1RA0LF_0RB1RG_1RE1LB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3382_06 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LC_1LA1LG_0LB1LD_1LE1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RC_1RA1RG_0RB1RD_1RE1LB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3382_07 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LC_1LA1LG_0LB1RC_1LE1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RC_1RA1RG_0RB1LC_1RE1LB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_3382_08 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LD_0LD1RE_1LA1LB_1RG1RA_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_3382_09 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LF_0LA0LA_1LA1LC_1RG---_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RF_0RA0RA_1RA1RC_1LG---_0LD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3382_10 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LF_1LA---_0LB0RG_1LE1RB_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RF_1RA---_0RB0LG_1RE1LB_0RC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3382_11 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LF_1LA---_0LB1LD_1LG1RB_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RF_1RA---_0RB1RD_1RG1LB_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3382_12 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LG_0LE1LG_1RF1LD_0RC---_0RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3382_13 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LG_1LA---_0LB1LD_1LE1RB_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RG_1RA---_0RB1RD_1RE1LB_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3382_14 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LG_1LA---_0LB1LD_1LE1RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RG_1RA---_0RB1RD_1RE1LB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.
