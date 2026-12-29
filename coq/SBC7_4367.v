(* SBC7_4367.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4367) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4367_00 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA---_1LE0RD_0RF0LC_1LC1RD_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA---_1RE0LD_0LF0RC_1RC1LD_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=101001 d1=101101 d1a=1011 *)
Lemma sbc7_4367_01 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA0LF_1LE1RF_1LC0LD_0RC1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA0RF_1RE1LF_1RC0RD_0LC1RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat D C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4367_02 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA0RA_1LE---_1LF1LB_0LG1LF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA0LA_1RE---_1RF1RB_0RG1RF_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4367_03 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA0RB_1LE1RA_0LF---_0LA0LA_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4367_04 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA0RB_1LE1RA_0LF---_0LA0RE_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4367_05 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA0RB_1LE1RA_0LF---_1RE0LA_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4367_06 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA0RB_1LE1RA_0LF---_1RE0LA_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=10 d1=11 d1a=11 *)
Lemma sbc7_4367_07 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA1LA_1LE0RB_1LF---_1LC1RF_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA1RA_1RE0LB_1RF---_1RC1LF_1RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4367_08 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LC1RB_0LA1LE_0LF---_1LA1LD_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RC1LB_0RA1RE_0RF---_1RA1RD_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4367_09 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LD---_1LE1RB_1RD1LF_1LA1LG_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RD---_1RE1LB_1LD1RF_1RA1RG_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_4367_10 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LD0RF_0LE0LC_1RF0LC_1RG---_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4367_11 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LD1RB_1LE0RA_0RE1LF_1LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RD1LB_1RE0LA_0LE1RF_1RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4367_12 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LD1RB_1LE0RA_1LG0LF_0RD---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RD1LB_1RE0LA_1RG0RF_0LD---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4367_13 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LD1RB_1LE0RA_1LG1LF_1LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RD1LB_1RE0LA_1RG1RF_1RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=010101 d1=011101 d1a=- *)
Lemma sbc7_4367_14 : ~halts (TM_from_str "1RB0LG_0RC0RD_1RD0LE_1LE0RA_1LG0LF_1LC---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1LD0RE_1RE0LA_1RG0RF_1RC---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1;0;1] [0;1;1;1;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.
