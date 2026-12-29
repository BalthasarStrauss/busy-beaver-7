(* SBC7_4307.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4307) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_4307_00 : ~halts (TM_from_str "1RB0LG_0LC1LF_1RE1LD_1LB0RF_0RD1LA_0LC1RE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RF_1LE1RD_1RB0LF_0LD1RA_0RC1LE_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4307_01 : ~halts (TM_from_str "1RB0LG_0LC1LF_1RE1RD_0LE---_1LA0LF_0LG0RG_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RF_1LE1LD_0RE---_1RA0RF_0RG0LG_1LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4307_02 : ~halts (TM_from_str "1RB0LG_0LC1LF_1RF1LD_1LE0RB_0LC1RA_0RD---_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RF_1LF1RD_1RE0LB_0RC1LA_0LD---_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4307_03 : ~halts (TM_from_str "1RB0LG_0LC1LG_0LE0RD_1LC0LB_1LF1LD_1LA1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RG_0RE0LD_1RC0RB_1RF1RD_1RA1LA_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4307_04 : ~halts (TM_from_str "1RB0LG_0LC1LG_1LD1RC_1LF1RE_0LA0RC_1LE1LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RG_1RD1LC_1RF1LE_0RA0LC_1RE1RA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4307_05 : ~halts (TM_from_str "1RB0LG_0LC1LG_1LE0RD_1RC1LB_0RD0LF_1LA---_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RG_1RE0LD_1LC1RB_0LD0RF_1RA---_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4307_06 : ~halts (TM_from_str "1RB0LG_0LC1LG_1LE0RD_1RC1LB_1RB0LF_1LA---_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RG_1RE0LD_1LC1RB_1LB0RF_1RA---_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4307_07 : ~halts (TM_from_str "1RB0LG_0LC1LG_1RE1LD_0LB0RA_0RF---_0RG0RE_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4307_08 : ~halts (TM_from_str "1RB0LG_0LC1LG_1RE1LD_0LB0RA_0RF---_1RG0RE_0LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4307_09 : ~halts (TM_from_str "1RB0LG_0LC1RA_0LG0RD_0RE---_0RF0RC_1LB1RG_1RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4307_10 : ~halts (TM_from_str "1RB0LG_0LC1RA_0LG0RD_0RE---_0RF1RD_1LB1RG_1RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110011 d1a=11 *)
Lemma sbc7_4307_11 : ~halts (TM_from_str "1RB0LG_0LC1RA_0RA0LD_1RE1LC_1RF---_0RG0RE_1LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;0;1;1] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111111 d1a=1 *)
Lemma sbc7_4307_12 : ~halts (TM_from_str "1RB0LG_0LC1RA_1LA0RD_0RE0LC_1RF---_1RC1RE_1LE1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_4307_13 : ~halts (TM_from_str "1RB0LG_0LC1RA_1LF0RD_1RE0LC_0RC0RB_1LA---_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4307_14 : ~halts (TM_from_str "1RB0LG_0LC1RA_1RE1LD_1LB0LF_0RD0LA_0RC---_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LA_1LE1RD_1RB0RF_0LD0RA_0LC---_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
