(* SBC7_10739.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10739) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_10739_00 : ~halts (TM_from_str "1RB1RB_1RC1LF_1RD0RC_1LE0RA_0LG0LB_1LE1RE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10739_01 : ~halts (TM_from_str "1RB1RB_1RC1LF_1RD0RC_1LE0RA_0LG0LB_1LE1RE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_10739_02 : ~halts (TM_from_str "1RB1RB_1RC1LF_1RD0RG_1LE0RA_0LA0LB_1LE1RE_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10739_03 : ~halts (TM_from_str "1RB1RB_1RC1LF_1RD0RG_1LE0RA_0LB0LB_1LE1RE_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10739_04 : ~halts (TM_from_str "1RB1RB_1RC1LF_1RD1RG_1LE0RG_0RA0LB_0LD1RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_10739_05 : ~halts (TM_from_str "1RB1RB_1RC1LG_1LD0RA_1LE0LD_0LA0LF_---0LB_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RG_1RD0LA_1RE0RD_0RA0RF_---0RB_0LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10739_06 : ~halts (TM_from_str "1RB1RB_1RC1LG_1LD0RA_1LE0LD_0LA0LF_---0LB_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RG_1RD0LA_1RE0RD_0RA0RF_---0RB_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10739_07 : ~halts (TM_from_str "1RB1RB_1RC1LG_1LD0RA_1LE0LD_0LA0LF_---0LG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RG_1RD0LA_1RE0RD_0RA0RF_---0RG_1LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_10739_08 : ~halts (TM_from_str "1RB1RB_1RC1LG_1LD0RA_1LE0LD_0LA1LF_---1LG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RG_1RD0LA_1RE0RD_0RA1RF_---1RG_0RD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_10739_09 : ~halts (TM_from_str "1RB1RB_1RC1LG_1LD0RA_1LF0LE_---0LD_0LA1LB_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RG_1RD0LA_1RF0RE_---0RD_0RA1RB_0RD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;1;0] [0;1;1;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_10739_10 : ~halts (TM_from_str "1RB1RB_1RC1LG_1LD1RD_0RF0LE_1RA1LD_1RA0RB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10739_11 : ~halts (TM_from_str "1RB1RB_1RC1LG_1RD1RE_1LE0RE_0RA0LF_---1LG_0LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10739_12 : ~halts (TM_from_str "1RB1RB_1RC1RA_1LD0RG_1LE0LD_1RF0LD_1LA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10739_13 : ~halts (TM_from_str "1RB1RB_1RC1RA_1LD0RG_1RF0LE_1LD0LE_1LA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10739_14 : ~halts (TM_from_str "1RB1RB_1RC1RB_1LD0RB_0LA0LE_1LF1LC_---0LG_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LB_1RD0LB_0RA0RE_1RF1RC_---0RG_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
