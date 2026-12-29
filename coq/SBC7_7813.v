(* SBC7_7813.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7813) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=101 d1a=1 *)
Lemma sbc7_7813_00 : ~halts (TM_from_str "1RB1LC_1LC1RG_1RB0LD_1RE0LA_1LF0RB_---1LA_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7813_01 : ~halts (TM_from_str "1RB1LC_1LC1RG_1RB0RD_0RC1LE_0LF---_0LG0LA_1RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7813_02 : ~halts (TM_from_str "1RB1LC_1LC1RG_1RB0RD_0RC1LE_0LF---_0LG1LB_1RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7813_03 : ~halts (TM_from_str "1RB1LC_1LC1RG_1RB0RD_0RC1LE_0LF---_0LG1RF_1RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_7813_04 : ~halts (TM_from_str "1RB1LC_1LC1RG_1RC0LD_1RE0LA_1RF---_0RG1RE_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_7813_05 : ~halts (TM_from_str "1RB1LC_1LC1RG_1RC0LD_1RE0LA_1RF1LC_1RA1RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7813_06 : ~halts (TM_from_str "1RB1LC_1LC1RG_1RF1RD_1LA0RE_0RB0LD_---1LD_1LG0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_7813_07 : ~halts (TM_from_str "1RB1LC_1RC---_0LA1RD_0RF0LE_0LB0LF_0RG0RF_1LE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7813_08 : ~halts (TM_from_str "1RB1LC_1RC---_0LD0RA_1RE0RD_1LF1RG_0LA0LF_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_0RD0LA_1LE0LD_1RF1LG_0RA0RF_1LC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7813_09 : ~halts (TM_from_str "1RB1LC_1RC---_0LD0RE_1RE1LC_0RF0LB_1RA1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7813_10 : ~halts (TM_from_str "1RB1LC_1RC---_0LD0RE_1RE1LC_0RF0LB_1RA1RG_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7813_11 : ~halts (TM_from_str "1RB1LC_1RC---_0LD0RE_1RF1LC_0RF0LB_0RG0LC_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_7813_12 : ~halts (TM_from_str "1RB1LC_1RC---_0LD0RF_1LF1LE_1RE1RF_0RG0LA_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_7813_13 : ~halts (TM_from_str "1RB1LC_1RC---_0LD1LC_0RE0LA_1RF0RC_0RG0RE_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=010011 d1a=- *)
Lemma sbc7_7813_14 : ~halts (TM_from_str "1RB1LC_1RC---_0LD1LF_1LE0LA_1RF0RE_0RG1RE_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [0;1;0;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1] 15000%N. Qed.
