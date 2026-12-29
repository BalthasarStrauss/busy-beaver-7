(* SBC7_4664.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4664) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4664_00 : ~halts (TM_from_str "1RB0RA_0RC1RC_1LD0RE_1LE0RC_1RA0LF_0LB1LG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4664_01 : ~halts (TM_from_str "1RB0RA_0RC1RC_1LD0RE_1LE0RC_1RA0LF_0LB1LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4664_02 : ~halts (TM_from_str "1RB0RA_0RC1RC_1LD0RE_1LE0RC_1RA0LF_1LD0LG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4664_03 : ~halts (TM_from_str "1RB0RA_0RC1RC_1LD0RE_1LE0RC_1RA0LF_1LD1LG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4664_04 : ~halts (TM_from_str "1RB0RA_0RC1RC_1LD0RE_1LE0RC_1RA0LF_1LD1LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4664_05 : ~halts (TM_from_str "1RB0RA_0RC1RC_1LD0RF_0LE0RA_1LG1LF_0LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LC_1RD0LF_0RE0LA_1RG1RF_0RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=0011 *)
Lemma sbc7_4664_06 : ~halts (TM_from_str "1RB0RA_0RC1RC_1LD0RG_0LE0RA_1RA0LF_0LB0LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=10011 *)
Lemma sbc7_4664_07 : ~halts (TM_from_str "1RB0RA_0RC1RC_1LD0RG_0LE0RA_1RA0LF_0LB1RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=0011 *)
Lemma sbc7_4664_08 : ~halts (TM_from_str "1RB0RA_0RC1RC_1LD0RG_0LE0RA_1RA0LF_1LD0LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=10011 *)
Lemma sbc7_4664_09 : ~halts (TM_from_str "1RB0RA_0RC1RC_1LD0RG_0LE0RA_1RA0LF_1LD1RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4664_10 : ~halts (TM_from_str "1RB0RA_0RC1RC_1LD1LG_1LE---_0LF0LD_1RB0LC_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LC_1RD1RG_1RE---_0RF0RD_1LB0RC_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4664_11 : ~halts (TM_from_str "1RB0RA_0RC1RC_1LD1LG_1LE---_0LF0LD_1RG0LC_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LC_1RD1RG_1RE---_0RF0RD_1LG0RC_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4664_12 : ~halts (TM_from_str "1RB0RA_0RC1RC_1LD1RB_0LE0RA_1LG1LF_0LG---_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LC_1RD1LB_0RE0LA_1RG1RF_0RG---_1RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4664_13 : ~halts (TM_from_str "1RB0RA_0RC1RC_1RD0RE_1LC---_1RA0LF_1LG1LF_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4664_14 : ~halts (TM_from_str "1RB0RA_0RC1RD_0LD0LD_0RE1LF_1RC---_1LG0RF_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
