(* SBC7_6144.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6144) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6144_00 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RD1LB_0RE1RG_---1RA_1RG0RD_1LC1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6144_01 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RD1LB_0RE1RG_---1RA_1RG0RD_1LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6144_02 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RE1LA_---0LE_0RF0LB_1LB0RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1LE1RA_---0RE_0LF0RB_1RB0LG_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6144_03 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RE1LA_---0LE_0RF0LB_1LB0RG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1LE1RA_---0RE_0LF0RB_1RB0LG_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6144_04 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RE1LA_---0LE_0RF0LB_1LB1RG_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1LE1RA_---0RE_0LF0RB_1RB1LG_0LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6144_05 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RE1LA_0RF0LE_0RF0LG_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1LE1RA_0LF0RE_0LF0RG_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6144_06 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RE1LA_1LG0LE_0RF0LB_1LB0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1LE1RA_1RG0RE_0LF0RB_1RB0LB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6144_07 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RE1LA_1RC0LE_0RF0LG_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1LE1RA_1LC0RE_0LF0RG_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6144_08 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RG1LA_---0LE_0RF0LB_1LB1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1LG1RA_---0RE_0LF0RB_1RB1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6144_09 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RG1LA_---0LE_0RF0LB_1LB1RG_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1LG1RA_---0RE_0LF0RB_1RB1LG_0LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_6144_10 : ~halts (TM_from_str "1RB0RF_0LC1LE_---0LD_1LA1LC_1LD1LF_1RG0LA_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RE_---0RD_1RA1RC_1RD1RF_1LG0RA_1LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_6144_11 : ~halts (TM_from_str "1RB0RF_0LC1LE_---0RD_1LE1RA_1LF0LG_1RC0LD_1LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RE_---0LD_1RE1LA_1RF0RG_1LC0RD_1RF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_6144_12 : ~halts (TM_from_str "1RB0RF_0LC1LE_---1LD_1LE1LC_1RA0LG_1RE0RG_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RE_---1RD_1RE1RC_1LA0RG_1LE0LG_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6144_13 : ~halts (TM_from_str "1RB0RF_0LC1LE_0LD1LC_1RA0LA_0LG0RA_1RA1LE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RE_0RD1RC_1LA0RA_0RG0LA_1LA1RE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_6144_14 : ~halts (TM_from_str "1RB0RF_0LC1LE_0RE0LD_1LE1LD_1RA0LA_0LC1RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RE_0LE0RD_1RE1RD_1LA0RA_0RC1LG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
