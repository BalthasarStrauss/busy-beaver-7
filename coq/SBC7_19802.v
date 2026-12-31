(* SBC7_19802.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19802) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19802_00 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RA_1RB0LA_0RB0LG_1LD1RE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19802_01 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RA_1RB0LA_0RB1LG_1LD1RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19802_02 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RA_1RB0LA_0RB1LG_1LD1RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19802_03 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RA_1RB0LA_0RB1LG_1LD1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19802_04 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RA_1RB0LA_0RE0LC_---1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19802_05 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RA_1RB0LA_0RE0LC_---1RG_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19802_06 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RA_1RB0LA_0RE0LC_0RG1RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19802_07 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RA_1RB0LA_0RE0LC_1RC1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19802_08 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RA_1RE0LA_0RB0LF_1LD0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19802_09 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RA_1RG0LA_1RB0LA_---1LD_0RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19802_10 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LE_---0LA_0LB0RF_0LC0RG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RE_---0RA_0RB0LF_0RC0LG_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19802_11 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LE_---0LA_0LB0RF_0LC1RG_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RE_---0RA_0RB0LF_0RC1LG_1LC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19802_12 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LG_0RG0RE_0LB1LF_0LA0RC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RG_0LG0LE_0RB1RF_0RA0LC_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_19802_13 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1RA_---0LA_1LF0RG_0RB0RG_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19802_14 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1RA_---0LA_1LF0RG_0RD0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.
