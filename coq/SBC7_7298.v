(* SBC7_7298.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7298) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7298_00 : ~halts (TM_from_str "1RB1LB_0RC1LG_0LD0RC_1RE1LA_0RF0LC_1LC0RC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RG_0RD0LC_1LE1RA_0LF0RC_1RC0LC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7298_01 : ~halts (TM_from_str "1RB1LB_0RC1LG_0LD0RD_1RE1LA_0RF0LC_1LC1LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RG_0RD0LD_1LE1RA_0LF0RC_1RC1RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7298_02 : ~halts (TM_from_str "1RB1LB_0RC1LG_0LD0RD_1RE1LA_0RF0LC_1LC1RE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RG_0RD0LD_1LE1RA_0LF0RC_1RC1LE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7298_03 : ~halts (TM_from_str "1RB1LB_0RC1LG_0LD1LE_1RE1LA_0RF0LC_1LC0RC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RG_0RD1RE_1LE1RA_0LF0RC_1RC0LC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7298_04 : ~halts (TM_from_str "1RB1LB_0RC1LG_1LD0RA_0LE1LG_1LB0LF_1RG---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RG_1RD0LA_0RE1RG_1RB0RF_1LG---_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7298_05 : ~halts (TM_from_str "1RB1LB_0RC1LG_1LD0RA_0LE1LG_1RF0LF_1LG---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RG_1RD0LA_0RE1RG_1LF0RF_1RG---_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7298_06 : ~halts (TM_from_str "1RB1LB_0RC1RB_1LC1LD_0LE0LG_0LF0RF_1RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LB_1RC1RD_0RE0RG_0RF0LF_1LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7298_07 : ~halts (TM_from_str "1RB1LB_0RC1RB_1LC1LD_0LE0LG_1LF0RA_1RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LB_1RC1RD_0RE0RG_1RF0LA_1LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7298_08 : ~halts (TM_from_str "1RB1LB_0RC1RB_1LC1LD_0LE0LG_1LF0RF_1RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LB_1RC1RD_0RE0RG_1RF0LF_1LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_7298_09 : ~halts (TM_from_str "1RB1LB_0RC1RB_1LD1RG_0LE---_1LF0LB_0RA0RB_1RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111010 d1=110010 d1a=11 *)
Lemma sbc7_7298_10 : ~halts (TM_from_str "1RB1LB_0RC1RB_1RD1RE_0LE0RG_1LA1LF_0RA0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;0;0;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111010 d1=110010 d1a=11 *)
Lemma sbc7_7298_11 : ~halts (TM_from_str "1RB1LB_0RC1RB_1RD1RE_0LE0RG_1LA1LF_0RC0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;0;0;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_7298_12 : ~halts (TM_from_str "1RB1LB_0RC1RB_1RD1RE_0LE0RG_1LC1LF_0RA0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_7298_13 : ~halts (TM_from_str "1RB1LB_0RC1RB_1RD1RE_0LE0RG_1LC1LF_0RC0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7298_14 : ~halts (TM_from_str "1RB1LB_0RC1RC_1LD0LG_1LE0RG_1LA0LF_0RD---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LC_1RD0RG_1RE0LG_1RA0RF_0LD---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.
