(* SBC7_13927.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13927) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13927_00 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LC_1LA1LG_0LB1RB_1LE1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RC_1RA1RG_0RB1LB_1RE1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13927_01 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LF_0LA---_0RC0LB_0RG---_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_13927_02 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LF_0LA---_0RC0LF_0RG0RD_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13927_03 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LF_0LA---_0RC0LF_0RG0RD_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13927_04 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LF_0LA0LA_1RC0LB_0RG---_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13927_05 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LF_0LA0LB_0RC1RG_0RG---_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13927_06 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LF_0LA0RE_1RC0LB_0RG---_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13927_07 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LF_1LA---_0LB0RG_1LE1RB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RF_1RA---_0RB0LG_1RE1LB_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13927_08 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LF_0LG0RD_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_13927_09 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LF_0LG0RD_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13927_10 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LF_0LG0RD_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13927_11 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LF_0LG0RD_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13927_12 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LF_0LG1RB_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13927_13 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LF_0LG1RE_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_13927_14 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LF_0RG0RD_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.
