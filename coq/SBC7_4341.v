(* SBC7_4341.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4341) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4341_00 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0RF_0LE1RB_0RF1LC_0LA1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0LF_0RE1LB_0LF1RC_0RA1LB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4341_01 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0RF_0LE1RB_1RB1LC_0LA0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0LF_0RE1LB_1LB1RC_0RA0LD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4341_02 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0RF_0LE1RB_1RB1LC_0LE1LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0LF_0RE1LB_1LB1RC_0RE1RB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4341_03 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0RF_0LE1RB_1RB1LC_0LE1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0LF_0RE1LB_1LB1RC_0RE1LB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_4341_04 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD0LD_1LE0RF_0LF1LB_1RC1LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1LD0RD_1RE0LF_0RF1RB_1LC1RF_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4341_05 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD0RE_1RE0LE_0RF0LG_1LG1RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4341_06 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD0RE_1RE1LG_0RF---_1LG1RB_0LD1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4341_07 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD0RE_1RE1LG_0RF---_1LG1RB_0LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4341_08 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD1RC_0RE---_1LF0RA_0LA1RB_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4341_09 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD1RC_0RE1RF_1LF0RA_0LA---_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000101 d1=010101 d1a=0101 *)
Lemma sbc7_4341_10 : ~halts (TM_from_str "1RB0LG_0RC0LB_1LD0LB_0LE0LF_1RF1LC_1RA0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RB_1RD0RB_0RE0RF_1LF1RC_1LA0RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4341_11 : ~halts (TM_from_str "1RB0LG_0RC0LB_1LD1RF_0LE0RB_1RB0LB_0RD1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_4341_12 : ~halts (TM_from_str "1RB0LG_0RC0LC_0RD1RA_1LE1RD_0LF1RG_0LA---_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4341_13 : ~halts (TM_from_str "1RB0LG_0RC0LC_1LA0LD_0LA1RE_0RF---_1RC0RA_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RC_1RA0RD_0RA1LE_0LF---_1LC0LA_1RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4341_14 : ~halts (TM_from_str "1RB0LG_0RC0LC_1LD0RF_0LE---_1RE1LF_0LA0RF_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RC_1RD0LF_0RE---_1LE1RF_0RA0LF_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
