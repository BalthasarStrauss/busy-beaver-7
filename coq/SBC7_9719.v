(* SBC7_9719.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9719) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9719_00 : ~halts (TM_from_str "1RB1LF_0LC1RA_1RD1LB_0RE0LF_1LB1RC_---0RG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9719_01 : ~halts (TM_from_str "1RB1LF_0LC1RB_---0RD_1RE0LF_1LA1LB_1LD1LG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LB_---0LD_1LE0RF_1RA1RB_1RD1RG_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9719_02 : ~halts (TM_from_str "1RB1LF_0LC1RB_---0RD_1RE0LF_1LA1RB_1LG1LC_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LB_---0LD_1LE0RF_1RA1LB_1RG1RC_0RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9719_03 : ~halts (TM_from_str "1RB1LF_0LC1RB_---1LD_1LE0RF_0RF1LB_1LG1RE_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LB_---1RD_1RE0LF_0LF1RB_1RG1LE_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9719_04 : ~halts (TM_from_str "1RB1LF_0LC1RB_0LA1RD_0RE0LC_1LC0RC_0LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LB_0RA1LD_0LE0RC_1RC0LC_0RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9719_05 : ~halts (TM_from_str "1RB1LF_0LC1RB_0LE0RD_1RE---_1LA0RG_0RG0LA_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_9719_06 : ~halts (TM_from_str "1RB1LF_0LC1RB_1LA0RD_0RE---_0RF0LF_1LG0RB_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LB_1RA0LD_0LE---_0LF0RF_1RG0LB_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_9719_07 : ~halts (TM_from_str "1RB1LF_0LC1RB_1LA0RD_0RE0LB_1RC0LF_1LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LB_1RA0LD_0LE0RB_1LC0RF_1RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_9719_08 : ~halts (TM_from_str "1RB1LF_0LC1RB_1LA0RD_0RE0LG_1RC0LF_1LG---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LB_1RA0LD_0LE0RG_1LC0RF_1RG---_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_9719_09 : ~halts (TM_from_str "1RB1LF_0LC1RB_1LA0RD_0RE0LG_1RC0LF_1LG---_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LB_1RA0LD_0LE0RG_1LC0RF_1RG---_0RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9719_10 : ~halts (TM_from_str "1RB1LF_0LC1RB_1LE1RD_0RC1LF_0LA---_0LG0RB_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LB_1RE1LD_0LC1RF_0RA---_0RG0LB_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9719_11 : ~halts (TM_from_str "1RB1LF_0LC1RB_1LF0RD_1RE---_1LA0RG_0RG0LA_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9719_12 : ~halts (TM_from_str "1RB1LF_0LC1RB_1LF0RD_1RE0LC_0RB0RA_0LD1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LB_1RF0LD_1LE0RC_0LB0LA_0RD1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9719_13 : ~halts (TM_from_str "1RB1LF_0LC1RC_0LA1RD_0RE---_1LC0RC_0LG0LD_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LC_0RA1LD_0LE---_1RC0LC_0RG0RD_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9719_14 : ~halts (TM_from_str "1RB1LF_0LC1RC_0LA1RD_0RE---_1LC0RC_0LG1LC_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LC_0RA1LD_0LE---_1RC0LC_0RG1RC_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
