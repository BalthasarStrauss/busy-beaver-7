(* SBC7_1166.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1166) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_1166_00 : ~halts (TM_from_str "1RB0LA_1RC1LE_0RD---_1RE1RG_0LB1RF_0RB0LG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1166_01 : ~halts (TM_from_str "1RB0LA_1RC1LF_0LC0RD_0RE---_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_1166_02 : ~halts (TM_from_str "1RB0LA_1RC1LF_0RD---_1LE1RG_0RB0LG_0LB1RE_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1166_03 : ~halts (TM_from_str "1RB0LA_1RC1LF_0RD0LE_1LE0RE_0LB0RE_0LC1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1RF_0LD0RE_1RE0LE_0RB0LE_0RC1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1166_04 : ~halts (TM_from_str "1RB0LA_1RC1LF_0RD0LE_1LE0RE_0LB1RC_0LC1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1RF_0LD0RE_1RE0LE_0RB1LC_0RC1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1166_05 : ~halts (TM_from_str "1RB0LA_1RC1RE_0RD1RC_1LE0RB_0LF---_1RG0LG_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1166_06 : ~halts (TM_from_str "1RB0LA_1RC1RE_1LD0LD_1RB1LD_1RF0RB_1RG1RE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 1%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1166_07 : ~halts (TM_from_str "1RB0LA_1RC1RE_1LD0LD_1RB1LD_1RF0RB_1RG1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1166_08 : ~halts (TM_from_str "1RB0LA_1RC1RF_0LD1LC_1RA1LE_0RB0LA_0RD0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1166_09 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD0LD_1RE1LD_1RG1RF_1RE0RB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 1%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1166_10 : ~halts (TM_from_str "1RB0LB_0LB1LC_1LD0LA_1LE0RF_0RD---_0RG1RF_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RB1RC_1RD0RA_1RE0LF_0LD---_0LG1LF_1RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1166_11 : ~halts (TM_from_str "1RB0LB_0LB1RC_1LD---_0LE1LD_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_1166_12 : ~halts (TM_from_str "1RB0LB_0LC---_0LD0LD_1RE1LF_0RF1RD_1LG0RE_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_0RD0RD_1LE1RF_0LF1LD_1RG0LE_1RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1166_13 : ~halts (TM_from_str "1RB0LB_0LC---_0LD0RD_1RE1LF_0RF1RF_1LG0LA_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_0RD0LD_1LE1RF_0LF1LF_1RG0RA_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1166_14 : ~halts (TM_from_str "1RB0LB_0LC---_0LF0RD_0RE1LG_1LC1RD_1RD1LE_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_0RF0LD_0LE1RG_1RC1LD_1LD1RE_0LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
