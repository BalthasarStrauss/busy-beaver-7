(* SBC7_10443.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10443) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10443_00 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD0LE_1RE1RG_1RF---_0LB0RC_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10443_01 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD1LA_1RE0LC_1LC1RC_---0LC_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD1RA_1LE0RC_1RC1LC_---0RC_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10443_02 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD1LF_1LE1RC_0LB---_0LG0RA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD1RF_1RE1LC_0RB---_0RG0LA_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10443_03 : ~halts (TM_from_str "1RB1LG_1RC1LF_1LD0RA_1LE0LD_1RB0RA_---0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_1RD0LA_1RE0RD_1LB0LA_---0RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10443_04 : ~halts (TM_from_str "1RB1LG_1RC1LF_1LD0RA_1LE0LD_1RB0RA_---0LE_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_1RD0LA_1RE0RD_1LB0LA_---0RE_1LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10443_05 : ~halts (TM_from_str "1RB1LG_1RC1LF_1LD1LG_1LE0LD_1RB0RA_---0LE_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_1RD1RG_1RE0RD_1LB0LA_---0RE_0RF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_10443_06 : ~halts (TM_from_str "1RB1LG_1RC1LF_1RD0RB_1LE0RA_0LA0LD_---0LE_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_10443_07 : ~halts (TM_from_str "1RB1LG_1RC1LF_1RD0RB_1LE0RA_0LA0LD_---0LE_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_10443_08 : ~halts (TM_from_str "1RB1LG_1RC1LF_1RD0RB_1LE0RA_0LA0LD_---0LE_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10443_09 : ~halts (TM_from_str "1RB1LG_1RC1LG_0RD---_0RE0RC_1RF1RB_0LB0LA_0LF0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10443_10 : ~halts (TM_from_str "1RB1LG_1RC1LG_0RD---_0RE0RC_1RF1RB_0LB0LA_0LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10443_11 : ~halts (TM_from_str "1RB1LG_1RC1LG_0RD---_0RE0RC_1RF1RB_0LB0LA_0LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10443_12 : ~halts (TM_from_str "1RB1LG_1RC1LG_1LD0RA_1LF0LE_---0LD_1RB0RA_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RG_1RD0LA_1RF0RE_---0RD_1LB0LA_0RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_10443_13 : ~halts (TM_from_str "1RB1LG_1RC1LG_1RD1RC_0RE0RB_0RF0LF_1LA---_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=1 *)
Lemma sbc7_10443_14 : ~halts (TM_from_str "1RB1LG_1RC1RA_0RD0RF_0RE0LE_1LF---_1RA0LA_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.
