(* SBC7_7602.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7602) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7602_00 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0RG_0RE0LF_1LF1RB_0LA---_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0LG_0LE0RF_1RF1LB_0RA---_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7602_01 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD1LD_0RE0LF_1LF1RG_0LA---_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD1RD_0LE0RF_1RF1LG_0RA---_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7602_02 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD1LD_0RE0LF_1LF1RG_0LA---_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD1RD_0LE0RF_1RF1LG_0RA---_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_7602_03 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD1LF_1LA0LB_1RB1LA_0RG---_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD1RF_1RA0RB_1LB1RA_0LG---_1RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_7602_04 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD1LF_1LA0LB_1RB1LE_1RF0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD1RF_1RA0RB_1LB1RE_1LF0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7602_05 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD1RD_1LA0RF_1RD---_1RG0LC_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD1LD_1RA0LF_1LD---_1LG0RC_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7602_06 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD1RG_0RE0LF_1LF1LB_0LA---_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD1LG_0LE0RF_1RF1RB_0RA---_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7602_07 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD1RG_0RE0LF_1LF1RB_0LA---_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD1LG_0LE0RF_1RF1LB_0RA---_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7602_08 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD1RG_0RE0LF_1LF1RB_0LA---_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD1LG_0LE0RF_1RF1LB_0RA---_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_7602_09 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LB0LD_1LA0LF_1RD---_1RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7602_10 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RB_1RE---_0RG0LF_0LA1LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7602_11 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA1RE_0LF0LB_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA1LE_0RF0RB_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7602_12 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA1RE_1LB0LF_0LG0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA1LE_1RB0RF_0RG0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7602_13 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA1RE_1LB0LF_0LG0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA1LE_1RB0RF_0RG0RD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7602_14 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA1RE_1LB0LF_1LG0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA1LE_1RB0RF_1RG0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
