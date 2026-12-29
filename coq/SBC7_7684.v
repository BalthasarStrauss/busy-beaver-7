(* SBC7_7684.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7684) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7684_00 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RE_0LA1RG_0LF0RE_1RB0LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LE_0RA1LG_0RF0LE_1LB0RD_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7684_01 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RE_0LA1RG_0LF1LB_0RD0LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LE_0RA1LG_0RF1RB_0LD0RD_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7684_02 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RE_0LA1RG_0LF1LB_1RB0LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LE_0RA1LG_0RF1RB_1LB0RD_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7684_03 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RE_0LA1RG_0LF1RB_0RD0LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LE_0RA1LG_0RF1LB_0LD0RD_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7684_04 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RE_0LA1RG_0LF1RB_1RB0LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LE_0RA1LG_0RF1LB_1LB0RD_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_7684_05 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RF_1LE---_0LA0LD_0RG1RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LF_1RE---_0RA0RD_0LG1LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_7684_06 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RF_1LE---_0LA0LD_1RG1RB_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LF_1RE---_0RA0RD_1LG1LB_0LC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_7684_07 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RF_1LE0LE_0LA1LD_0RG1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LF_1RE0RE_0RA1RD_0LG1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_7684_08 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RF_1LE0LE_0LA1LD_1RG1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LF_1RE0RE_0RA1RD_1LG1LB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_7684_09 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RF_1LE0LE_0LA1LD_1RG1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LF_1RE0RE_0RA1RD_1LG1LB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111011 d1=011011 d1a=01 *)
Lemma sbc7_7684_10 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RF_1LE0LE_0LA1LD_1RG1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LF_1RE0RE_0RA1RD_1LG1LB_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_7684_11 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RF_1LE0LG_0LA0LD_1LA1RB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LF_1RE0RG_0RA0RD_1RA1LB_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_7684_12 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RF_1LE0LG_0LA1LD_0RE1RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LF_1RE0RG_0RA1RD_0LE1LB_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_7684_13 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RF_1LE0LG_0LA1LD_0RE1RB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LF_1RE0RG_0RA1RD_0LE1LB_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_7684_14 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RF_1LE0LG_0LA1LD_0RE1RB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LF_1RE0RG_0RA1RD_0LE1LB_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
