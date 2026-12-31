(* SBC7_14304.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14304) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14304_00 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RG_1LE1RB_0LA0LF_1RG1LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14304_01 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD1RC_1LE0RB_0LA1RG_1LD0RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14304_02 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD1RC_1LE1RB_0LA1RG_0RD1LE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F B C [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_14304_03 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD1RG_1LE---_0LA1RB_0LE0RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_14304_04 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0RB_1LG1RE_0LC1LA_1LE1LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD0LB_1RG1LE_0RC1RA_1RE1RF_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14304_05 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1LE_0LE0LC_0LA0RE_0LC1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD1RE_0RE0RC_0RA0LE_0RC1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14304_06 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1LE_0LG0LC_0LA0RE_0LC0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD1RE_0RG0RC_0RA0LE_0RC0LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14304_07 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1LE_0LG0LC_0LA0RE_0LC1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD1RE_0RG0RC_0RA0LE_0RC1LB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14304_08 : ~halts (TM_from_str "1RB0LF_1RC1RE_1RD0LC_0LE---_0RA1LA_1LG0RE_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14304_09 : ~halts (TM_from_str "1RB0LF_1RC1RE_1RD0RB_1LC---_0LA0RA_1LG0RC_1LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14304_10 : ~halts (TM_from_str "1RB0LF_1RC1RE_1RD1LA_0LE---_0RA1LA_1LG0RE_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14304_11 : ~halts (TM_from_str "1RB0LF_1RC1RE_1RD1LA_1LB---_0RA0LC_1LG0RE_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14304_12 : ~halts (TM_from_str "1RB0LF_1RC1RE_1RD1LB_0LE---_0RA1LA_1LG0RE_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14304_13 : ~halts (TM_from_str "1RB0LF_1RC1RE_1RD1RD_0LE---_0RA1LA_1LG0RE_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14304_14 : ~halts (TM_from_str "1RB0LF_1RC1RF_0LC1RD_1LE0RF_0LA1LE_1RG0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
