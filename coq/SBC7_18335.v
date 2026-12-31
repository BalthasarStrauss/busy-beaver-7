(* SBC7_18335.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18335) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18335_00 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD1RF_0LA1RE_---1RF_1RG1RD_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18335_01 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD---_1RE0RC_1LF0RB_0LB0LA_1LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C D [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18335_02 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD---_1RE0RC_1LF0RB_0LB0LA_1LF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C D [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18335_03 : ~halts (TM_from_str "1RB0LB_1RC0RB_1LD0RE_1RA0LE_1RB1LF_0RF0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18335_04 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD1RB_0LA1LD_1RF0RC_0RB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18335_05 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD1RB_0LA1LD_1RF0RC_0RB1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18335_06 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD1RB_0LA1LD_1RF0RG_0RB0LA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18335_07 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD1RB_0LA1LD_1RF0RG_0RB0RC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18335_08 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD1RB_0LA1LD_1RF1RG_0RB0RC_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18335_09 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD1RB_---1LE_0LA1LE_1RG0RC_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18335_10 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD0RE_1RA0LE_1RB1LF_0RF0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18335_11 : ~halts (TM_from_str "1RB0LB_1RC1LC_1LD1RG_1RE1LE_1RA0RF_1LA0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18335_12 : ~halts (TM_from_str "1RB0LB_1RC1LD_0LD0LF_0LA0RE_1LD0RF_1RC0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18335_13 : ~halts (TM_from_str "1RB0LB_1RC1LD_0LD0LF_0LA0RE_1LD0RG_1RA0RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18335_14 : ~halts (TM_from_str "1RB0LB_1RC1LD_0LD1LF_0LA0RE_1LD0RF_1RC0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
