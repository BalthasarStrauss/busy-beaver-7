(* SBC7_4934.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4934) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_4934_00 : ~halts (TM_from_str "1RB0RB_0LC0LF_1RG1LD_1LE0LE_0RF0LB_0RC1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RF_1LG1RD_1RE0RE_0LF0RB_0LC1RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_4934_01 : ~halts (TM_from_str "1RB0RB_0LC0LF_1RG1LD_1LE0RA_0RF0LB_0RC1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RF_1LG1RD_1RE0LA_0LF0RB_0LC1RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_4934_02 : ~halts (TM_from_str "1RB0RB_0LC0LF_1RG1LD_1LE0RB_0RF0LB_0RC1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RF_1LG1RD_1RE0LB_0LF0RB_0LC1RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_4934_03 : ~halts (TM_from_str "1RB0RB_0LC0LF_1RG1LD_1LE1LB_0RF0LB_0RC1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RF_1LG1RD_1RE1RB_0LF0RB_0LC1RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4934_04 : ~halts (TM_from_str "1RB0RB_0LC0LG_0LF0RD_1RE1LC_1RF0RE_1LD1RA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4934_05 : ~halts (TM_from_str "1RB0RB_0LC0LG_0LF0RD_1RE1LC_1RF0RE_1LD1RA_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4934_06 : ~halts (TM_from_str "1RB0RB_0LC0LG_1LD0RC_0RE---_0RF1RE_1LF1LB_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1RD0LC_0LE---_0LF1LE_1RF1RB_1RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_4934_07 : ~halts (TM_from_str "1RB0RB_0LC0LG_1LD1LB_0RE0LF_0RA1RD_0LB---_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1RD1RB_0LE0RF_0LA1LD_0RB---_1LD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111010 d1=011010 d1a=- *)
Lemma sbc7_4934_08 : ~halts (TM_from_str "1RB0RB_0LC0LG_1LD1LB_0RE1LF_0RA1RD_1LB0LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1RD1RB_0LE1RF_0LA1LD_1RB0RB_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4934_09 : ~halts (TM_from_str "1RB0RB_0LC0LG_1RE1LD_0LE0RA_0RF0LB_1LB0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1LE1RD_0RE0LA_0LF0RB_1RB0LB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4934_10 : ~halts (TM_from_str "1RB0RB_0LC0LG_1RF1LD_1LE0LB_0RD1LB_0RA---_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1LF1RD_1RE0RB_0LD1RB_0LA---_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_4934_11 : ~halts (TM_from_str "1RB0RB_0LC0LG_1RF1LD_1LE0RA_0LC0LB_0RA---_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1LF1RD_1RE0LA_0RC0RB_0LA---_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_4934_12 : ~halts (TM_from_str "1RB0RB_0LC0LG_1RF1LD_1LE0RB_0LC0LB_0RA---_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1LF1RD_1RE0LB_0RC0RB_0LA---_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4934_13 : ~halts (TM_from_str "1RB0RB_0LC0LG_1RF1LD_1LE0RE_0LC1RF_0RD1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1LF1RD_1RE0LE_0RC1LF_0LD1RA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_4934_14 : ~halts (TM_from_str "1RB0RB_0LC0LG_1RF1LD_1LE1LB_0LC0LB_0RA---_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1LF1RD_1RE1RB_0RC0RB_0LA---_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
