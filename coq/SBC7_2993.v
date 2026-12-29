(* SBC7_2993.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2993) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_2993_00 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LD---_1LE1LA_0RF1RA_1RG1RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2993_01 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LD0RD_0LG1RE_0LB0LA_0RC---_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RF_1RD0LD_0RG1LE_0RB0RA_0LC---_1LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011110 d1=110110 d1a=1101 *)
Lemma sbc7_2993_02 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD0RC_1LE1RA_0LG1LA_---0RA_1RG0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2993_03 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD0RG_1LE0RA_0LB0LB_0RA1RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_2993_04 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD1RC_1RE1LF_1LF1RG_1RF0LA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2993_05 : ~halts (TM_from_str "1RB0LD_1RC1LG_0LD---_0LB1RE_0RF0LA_1LD0RD_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_0RD---_0RB1LE_0LF0RA_1RD0LD_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2993_06 : ~halts (TM_from_str "1RB0LD_1RC1LG_0LD---_0LE1LA_1RF0RF_1RA1RE_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2993_07 : ~halts (TM_from_str "1RB0LD_1RC1LG_0LD---_1RE1LA_1RF0RF_1RA1RE_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_2993_08 : ~halts (TM_from_str "1RB0LD_1RC1LG_0LD0RB_1LE0RE_1RF0LC_1LE0RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2993_09 : ~halts (TM_from_str "1RB0LD_1RC1LG_0LD0RF_1LB0RE_0RC---_1LD1RC_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_0RD0LF_1RB0LE_0LC---_1RD1LC_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2993_10 : ~halts (TM_from_str "1RB0LD_1RC1LG_0RD---_0RE0RC_1RF1RB_0LB0LA_0LF0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2993_11 : ~halts (TM_from_str "1RB0LD_1RC1LG_0RD---_0RE0RC_1RF1RB_0LB0LA_0LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2993_12 : ~halts (TM_from_str "1RB0LD_1RC1LG_0RD---_0RE0RC_1RF1RB_0LB0LA_0LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_2993_13 : ~halts (TM_from_str "1RB0LD_1RC1LG_0RD0RA_1RE0LF_1RF0RB_1LA1LD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_2993_14 : ~halts (TM_from_str "1RB0LD_1RC1LG_0RD0RF_1LE0RB_0LA0LD_1RG---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
