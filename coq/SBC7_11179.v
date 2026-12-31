(* SBC7_11179.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11179) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_11179_00 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD0RA_1LB1LE_1RA1LF_1RG1LC_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;1;1] [1;1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11179_01 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD0RC_0RA0LE_1LB1LF_1LA---_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RG_1RD0LC_0LA0RE_1RB1RF_1RA---_0RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_11179_02 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD0RE_1LF1LE_1RD0RA_0LB1LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RG_1RD0LE_1RF1RE_1LD0LA_0RB1RD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11179_03 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD0RE_1RF1LA_0RF0LE_1LA0RB_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11179_04 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD0RF_1LB0RE_---0RC_1RA1RG_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11179_05 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD1RF_1LB1RE_0RA0LC_1RD---_0LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11179_06 : ~halts (TM_from_str "1RB1RC_1RC0LG_1RD1RC_0LE1RE_0RA1RF_1LB---_0LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11179_07 : ~halts (TM_from_str "1RB1RC_1RC0LG_1RD1RG_0LE1RE_0RA1RF_1LB---_0LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11179_08 : ~halts (TM_from_str "1RB1RC_1RC0LG_1RD1RG_0LE1RE_0RA1RF_1LC---_0LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=101101 d1a=1 *)
Lemma sbc7_11179_09 : ~halts (TM_from_str "1RB1RC_1RC0RA_0RD0RG_1LE0LD_0LA0LF_1RA1LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=111011 d1a=1 *)
Lemma sbc7_11179_10 : ~halts (TM_from_str "1RB1RC_1RC0RA_1LD0RF_---0LE_0LA0LF_1RA1LG_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=111011 d1a=1 *)
Lemma sbc7_11179_11 : ~halts (TM_from_str "1RB1RC_1RC0RA_1LD0RF_0LA0LE_0RG0LF_1RA1LE_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=011010 d1=001010 d1a=001 *)
Lemma sbc7_11179_12 : ~halts (TM_from_str "1RB1RC_1RC0RA_1RD0LE_1LC1LG_1LD0LF_---0LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LA_1LD0RE_1RC1RG_1RD0RF_---0RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;1;0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001101 d1=010101 d1a=0101 *)
Lemma sbc7_11179_13 : ~halts (TM_from_str "1RB1RC_1RC0RA_1RD0LE_1LC1LG_1LD1LF_---0LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LA_1LD0RE_1RC1RG_1RD1RF_---0RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_11179_14 : ~halts (TM_from_str "1RB1RC_1RC0RA_1RD1LE_1LC0RB_1RD0RF_0LE0LG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.
