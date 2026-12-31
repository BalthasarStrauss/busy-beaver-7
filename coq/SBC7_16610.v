(* SBC7_16610.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16610) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_16610_00 : ~halts (TM_from_str "1RB1RA_1RC0LF_1LD0RF_1LA0LE_1LC0LD_1LD0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RF_1RD0LF_1RA0RE_1RC0RD_1RD0LG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_16610_01 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD1RF_0RE1RD_1LF1RC_0LB---_0LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=- *)
Lemma sbc7_16610_02 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD0RF_0LA0LE_0LE0LC_1RG1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_16610_03 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD1RA_---0LE_1RB0LF_1LE1LG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LA_1RD1LA_---0RE_1LB0RF_1RE1RG_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [1] [0] [0;0;1;0] [0;1;1;0] [1;1;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=1 *)
Lemma sbc7_16610_04 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD0RG_0LA0LE_0LG0RF_0LC---_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_16610_05 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD1RG_1RC0LE_1LF0LD_1LC---_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LB_1RD1LG_1LC0RE_1RF0RD_1RC---_1LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011000 d1=111000 d1a=1 *)
Lemma sbc7_16610_06 : ~halts (TM_from_str "1RB1RA_1RC0RC_0RD---_1RE0RG_0LF0LE_1RC1LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [0] [1;0;1;0] [0] [0;1;1;0;0;0] [1;1;1;0;0;0] [1;0;1;0;1;0] [1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16610_07 : ~halts (TM_from_str "1RB1RA_1RC0RD_0RD---_1RE0LF_1LD1LA_1LG1RC_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16610_08 : ~halts (TM_from_str "1RB1RA_1RC0RD_0RD---_1RE0LF_1LD1RA_1LG1RC_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_16610_09 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LD1RF_0LA0LE_0LG1LD_0RB0LE_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_16610_10 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LD1RF_0LA1RE_---1LF_0RB0LG_0LE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_16610_11 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LD1RF_0LA1RE_---1LF_0RB0LG_1LC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16610_12 : ~halts (TM_from_str "1RB1RA_1RC0RE_0LD0RB_0LF0RE_1LC0RF_1LG1RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C F [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16610_13 : ~halts (TM_from_str "1RB1RA_1RC0RF_0LD0LD_1RA0LE_1LD1RE_0RC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_16610_14 : ~halts (TM_from_str "1RB1RA_1RC0RF_0LD0LE_1LF0RE_1LB1LC_0RA0LG_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.
