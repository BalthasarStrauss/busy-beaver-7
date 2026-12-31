(* SBC7_11321.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11321) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11321_00 : ~halts (TM_from_str "1RB1RD_1LB0LC_1LD1RF_0LE0LG_1LF0RA_0RA0LB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RB0RC_1RD1LF_0RE0RG_1RF0LA_0LA0RB_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11321_01 : ~halts (TM_from_str "1RB1RD_1LB0RC_1LF1RD_0RE1LE_1LA0RG_0LD---_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11321_02 : ~halts (TM_from_str "1RB1RD_1LB1LC_1LD1RA_0RC1RE_1LF---_1RC0LG_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_11321_03 : ~halts (TM_from_str "1RB1RD_1LB1LC_1RA0LD_1LF0RE_1RA---_1RG1LF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RB1RC_1LA0RD_1RF0LE_1LA---_1LG1RF_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1111 d1a=11 *)
Lemma sbc7_11321_04 : ~halts (TM_from_str "1RB1RD_1LB1LC_1RA0LE_0RG0LE_1LF0RC_1LC0LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RB1RC_1LA0RE_0LG0RE_1RF0LC_1RC0RF_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11321_05 : ~halts (TM_from_str "1RB1RD_1LB1LC_1RA1RA_0RC1RE_1LF---_1RC0LG_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11321_06 : ~halts (TM_from_str "1RB1RD_1LB1RC_---0RD_1LE1RG_0LA0RF_0RD0LD_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11321_07 : ~halts (TM_from_str "1RB1RD_1LB1RC_0LD0LB_1RF1LE_0LC1RC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11321_08 : ~halts (TM_from_str "1RB1RD_1LB1RC_0LD0LB_1RF1LE_0LC1RE_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11321_09 : ~halts (TM_from_str "1RB1RD_1LB1RC_0LD0LD_1RF1LE_0LC1RC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11321_10 : ~halts (TM_from_str "1RB1RD_1LB1RC_0LD0LD_1RF1LE_0LC1RE_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11321_11 : ~halts (TM_from_str "1RB1RD_1LB1RC_0RF1LD_0LG1RE_---0RB_1LD1RA_1LC0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_11321_12 : ~halts (TM_from_str "1RB1RD_1LB1RC_0RF1LD_0LG1RE_---0RB_1LD1RA_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_11321_13 : ~halts (TM_from_str "1RB1RD_1LB1RC_0RF1LD_0LG1RE_---0RB_1LD1RA_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_11321_14 : ~halts (TM_from_str "1RB1RD_1LB1RC_0RF1LD_0LG1RE_---0RB_1LD1RA_1RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
