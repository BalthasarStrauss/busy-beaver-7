(* SBC7_5685.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5685) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5685_00 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RG_1RF1LE_1RD0LC_---0RB_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5685_01 : ~halts (TM_from_str "1RB0RD_1RC0RC_0LD---_0LG0RE_0RF1LA_1LD1RG_1RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_5685_02 : ~halts (TM_from_str "1RB0RD_1RC0RC_0LD0RA_1RD1LE_1LC1RF_1RG0RE_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5685_03 : ~halts (TM_from_str "1RB0RD_1RC0RC_0RD0LA_0LE0RA_1LF0LG_1RD0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_5685_04 : ~halts (TM_from_str "1RB0RD_1RC0RC_0RD0LA_0LE0RG_1LF0RA_1RD1LB_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_5685_05 : ~halts (TM_from_str "1RB0RD_1RC0RC_1LD1RF_1RA0LE_1LG0LC_1RG---_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5685_06 : ~halts (TM_from_str "1RB0RD_1RC0RC_1RD1RE_0LC---_0RF0RB_1LG0LF_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5685_07 : ~halts (TM_from_str "1RB0RD_1RC0RC_1RD1RE_0LC---_1RF0RB_0LG0LG_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5685_08 : ~halts (TM_from_str "1RB0RD_1RC0RD_0LA0RD_0RE---_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5685_09 : ~halts (TM_from_str "1RB0RD_1RC0RD_0LA1RC_0RE---_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5685_10 : ~halts (TM_from_str "1RB0RD_1RC0RD_1LD0RB_0LA0LE_1LF1LC_---0LG_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LD_1RD0LB_0RA0RE_1RF1RC_---0RG_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5685_11 : ~halts (TM_from_str "1RB0RD_1RC0RD_1LD0RB_0LA0LE_1LG1LF_0RC---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LD_1RD0LB_0RA0RE_1RG1RF_0LC---_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111010 d1=110110 d1a=- *)
Lemma sbc7_5685_12 : ~halts (TM_from_str "1RB0RD_1RC0RE_0LA0RA_0LE1RG_1LF---_1LC0LB_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LE_0RA0LA_0RE1LG_1RF---_1RC0RB_0RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5685_13 : ~halts (TM_from_str "1RB0RD_1RC0RE_0LD0RG_0RA0LE_1LF1RE_1RA0LB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5685_14 : ~halts (TM_from_str "1RB0RD_1RC0RE_0LD0RG_0RA0LE_1LF1RE_1RA0LB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
