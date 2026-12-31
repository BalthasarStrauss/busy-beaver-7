(* SBC7_14091.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14091) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14091_00 : ~halts (TM_from_str "1RB0LE_1RC1LG_0LD0RF_1LB0RE_0RC1LG_1RD---_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_14091_01 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD0RA_1RF0LA_1LD1RC_0RB1RF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14091_02 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD0RA_1RF0LA_1LD1RE_0RB1RF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14091_03 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD0RA_1RG0LE_1LD0LF_1LA---_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14091_04 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD1RD_0RF0LE_1RA1LD_1RC0RB_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14091_05 : ~halts (TM_from_str "1RB0LE_1RC1LG_1RD1LA_0LC0RG_1LD0RF_0RA1RF_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14091_06 : ~halts (TM_from_str "1RB0LE_1RC1LG_1RD1LC_1LA1RF_1RB1LD_---0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C G E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14091_07 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD0RE_1LA1RD_0RG0RF_0LC---_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14091_08 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD0RF_1LA1RD_---0LD_0RG1RB_0LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14091_09 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD0RF_1LA1RD_---0LD_1RG1RB_0LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14091_10 : ~halts (TM_from_str "1RB0LE_1RC1RA_0RD0RG_0LE0LC_1LA0LF_1LG1LA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14091_11 : ~halts (TM_from_str "1RB0LE_1RC1RA_0RD0RG_0LE0LE_1LA0LF_1LC1LA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14091_12 : ~halts (TM_from_str "1RB0LE_1RC1RA_0RD0RG_1LC0LE_1LA0LF_1LC0RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14091_13 : ~halts (TM_from_str "1RB0LE_1RC1RA_0RD0RG_1LC0LE_1LA0LF_1LG1LA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14091_14 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RF_1LA1LD_0LF0RA_0RC1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LF_1RA1RD_0RF0LA_0LC1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.
