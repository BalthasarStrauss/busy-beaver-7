(* SBC7_5807.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5807) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_5807_00 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0RA_0LE1LF_0RG1LA_1LD---_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0LA_0RE1RF_0LG1RA_1RD---_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_5807_01 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0RA_0LE1LF_0RG1LA_1LD---_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0LA_0RE1RF_0LG1RA_1RD---_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_5807_02 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0RA_0LE1LF_0RG1LA_1LD---_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0LA_0RE1RF_0LG1RA_1RD---_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5807_03 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0RD_0LA1RE_0LF---_1LG0RD_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0LD_0RA1LE_0RF---_1RG0LD_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5807_04 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0RD_0LA1RE_0LF---_1LG1LB_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0LD_0RA1LE_0RF---_1RG1RB_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5807_05 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0RD_0LA1RE_0LF---_1LG1RB_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0LD_0RA1LE_0RF---_1RG1LB_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5807_06 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0RD_0LA1RE_0LF0LB_1LC0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0LD_0RA1LE_0RF0RB_1RC0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5807_07 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0RD_0LA1RE_0LF0LB_1LC1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0LD_0RA1LE_0RF0RB_1RC1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5807_08 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0RD_0LE0LG_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0LD_0RE0RG_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5807_09 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0RD_0LE0RD_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0LD_0RE0LD_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5807_10 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0RD_0LE1LB_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0LD_0RE1RB_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5807_11 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0RD_0LE1RB_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0LD_0RE1LB_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5807_12 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0RD_1LA0RE_0LA0LF_1LG---_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0LD_1RA0LE_0RA0RF_1RG---_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5807_13 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0RD_1LA0RG_1LF0LE_0LB1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0LD_1RA0LG_1RF0RE_0RB1RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5807_14 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0RD_1LA0RG_1LF0LE_0LB1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0LD_1RA0LG_1RF0RE_0RB1RD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
