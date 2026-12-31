(* SBC7_11995.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11995) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11995_00 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RF1LD_1LE0RE_0LC1LG_0RD0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RE_1LF1RD_1RE0LE_0RC1RG_0LD0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=111011 d1=111111 d1a=11 *)
Lemma sbc7_11995_01 : ~halts (TM_from_str "1RB1RF_1LC0LF_0LF0LD_1RE1LC_0RC---_1RG1RA_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C A G (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11995_02 : ~halts (TM_from_str "1RB1RF_1LC0LF_0RD1LD_0LB1RE_1RA0LC_0RB1RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_11995_03 : ~halts (TM_from_str "1RB1RF_1LC0LF_0RG1LD_0LE---_1RF1LB_0RA0LC_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RF_0LG1RD_0RE---_1LF1RB_0LA0RC_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=1011 *)
Lemma sbc7_11995_04 : ~halts (TM_from_str "1RB1RF_1LC0LF_0RG1RD_1RG1RE_1LB0RC_0RA1LE_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110101 d1=110110 d1a=- *)
Lemma sbc7_11995_05 : ~halts (TM_from_str "1RB1RF_1LC0LF_1LD0LB_1RE0LA_0RA0RA_0LG1LB_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RF_1RD0RB_1LE0RA_0LA0LA_0RG1RB_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_11995_06 : ~halts (TM_from_str "1RB1RF_1LC0LF_1LD0LB_1RE0LG_---0LA_0RG1LC_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;1;0;1] [0;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=1011 *)
Lemma sbc7_11995_07 : ~halts (TM_from_str "1RB1RF_1LC0LF_1RD1RD_1RG1RE_1LB0RC_0RA1LE_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1110 d1a=1 *)
Lemma sbc7_11995_08 : ~halts (TM_from_str "1RB1RF_1LC0LF_1RE1LD_0LB1RB_---0RA_0RG0RC_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RF_1LE1RD_0RB1LB_---0LA_0LG0LC_1RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11995_09 : ~halts (TM_from_str "1RB1RF_1LC0LF_1RE1LD_1LC0LB_---0RA_0LD0RG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_11995_10 : ~halts (TM_from_str "1RB1RF_1LC0LF_1RG1RD_1RG1RE_1LB0RC_0RA1LE_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11995_11 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LA1LD_1LE---_1RF1LG_1LC0RA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_0RA1RD_1RE---_1LF1RG_1RC0LA_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11995_12 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LD0LB_1LE0RD_0RA---_0RG1RF_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_0RD0RB_1RE0LD_0LA---_0LG1LF_1RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_11995_13 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LD0LB_1LE0RG_0RA---_0RG0LC_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_0RD0RB_1RE0LG_0LA---_0LG0RC_1LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11995_14 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LD0LB_1LE1RG_0RA0LB_1RB---_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
