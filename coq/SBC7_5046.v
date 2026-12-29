(* SBC7_5046.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5046) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5046_00 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0RC_1RE1RA_1LB1RG_1RB0LE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5046_01 : ~halts (TM_from_str "1RB0RB_1RC1LF_1LD0RA_1LE0LD_1LA0LG_0LC0RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_1RD0LA_1RE0RD_1RA0RG_0RC0LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5046_02 : ~halts (TM_from_str "1RB0RB_1RC1LF_1LD0RD_1RB0LE_1LG0LC_---0RA_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5046_03 : ~halts (TM_from_str "1RB0RB_1RC1LF_1LD1RE_1LB0LD_0RB1RG_0LA0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_1RD1LE_1RB0RD_0LB1LG_0RA0RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5046_04 : ~halts (TM_from_str "1RB0RB_1RC1LF_1LD1RG_0LE0LD_1LF1LG_0LA---_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_1RD1LG_0RE0RD_1RF1RG_0RA---_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5046_05 : ~halts (TM_from_str "1RB0RB_1RC1LF_1LD1RG_1LE0LD_1LF1LG_0LA---_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_1RD1LG_1RE0RD_1RF1RG_0RA---_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5046_06 : ~halts (TM_from_str "1RB0RB_1RC1LF_1RD0RC_1LE1LG_1RC0LB_0RF0LD_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5046_07 : ~halts (TM_from_str "1RB0RB_1RC1LF_1RD0RC_1RE1RA_0RF0LE_0LG0LE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5046_08 : ~halts (TM_from_str "1RB0RB_1RC1LF_1RD0RC_1RE1RA_1LB1RG_0LE0LE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5046_09 : ~halts (TM_from_str "1RB0RB_1RC1LF_1RD0RC_1RE1RA_1LB1RG_1RB0LE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101000 d1=100100 d1a=1 *)
Lemma sbc7_5046_10 : ~halts (TM_from_str "1RB0RB_1RC1LG_0RD0LA_0RE0LF_1RF0RA_0LB---_1LC0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5046_11 : ~halts (TM_from_str "1RB0RB_1RC1LG_0RD0RA_1RE0LF_1RF0RB_1LD0LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5046_12 : ~halts (TM_from_str "1RB0RB_1RC1LG_0RD0RA_1RE0LF_1RF0RB_1LD1LC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5046_13 : ~halts (TM_from_str "1RB0RB_1RC1LG_0RD0RA_1RE0LF_1RF0RB_1LD1LC_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_5046_14 : ~halts (TM_from_str "1RB0RB_1RC1LG_1LD0RF_1LB0LE_0LD0RE_0RG---_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RG_1RD0LF_1RB0RE_0RD0LE_0LG---_1RE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
