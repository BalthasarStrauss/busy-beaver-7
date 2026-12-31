(* SBC7_16798.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16798) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16798_00 : ~halts (TM_from_str "1RB1RC_1RC1LF_1RD1RG_1LE0RB_---0LB_1LC1LG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16798_01 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RE_1RF1LA_0RF0LE_0LC0RB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16798_02 : ~halts (TM_from_str "1RB1RC_1RC1RB_0RD0RA_1RE0LD_0LF---_1RA1LG_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16798_03 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RE_1LA1LC_0RF0LC_0LA0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16798_04 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RE_1LA1LC_1RF0LC_1RC1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16798_05 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_1LA1LE_---0RF_0RG0LC_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16798_06 : ~halts (TM_from_str "1RB1RC_1RC1RC_0LD1RE_1RA0LC_1LD1RF_0RD0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16798_07 : ~halts (TM_from_str "1RB1RC_1RC1RD_0LB0RA_1LE---_0LG0LF_0RD0LC_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16798_08 : ~halts (TM_from_str "1RB1RC_1RC1RD_0LB0RA_1LE---_0LG0LF_1RE0LC_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16798_09 : ~halts (TM_from_str "1RB1RC_1RC1RD_0LB0RA_1LE---_1LG0LF_0RD0LC_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1111 d1a=11 *)
Lemma sbc7_16798_10 : ~halts (TM_from_str "1RB1RC_1RC1RD_1LC1LD_0RG0LE_1LF0RA_1LA0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LD_1RC1RD_0LG0RE_1RF0LA_1RA0RF_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16798_11 : ~halts (TM_from_str "1RB1RC_1RC1RE_1LD0LE_0LA0LC_0RF0RG_1RC---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16798_12 : ~halts (TM_from_str "1RB1RC_1RC1RE_1LD1LE_1LA1LD_---0LF_0LG0RA_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LE_1RD1RE_1RA1RD_---0RF_0RG0LA_0LC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16798_13 : ~halts (TM_from_str "1RB1RC_1RC1RE_1LD1LF_0LF0LE_0LC1LF_0LA0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LE_1RD1RF_0RF0RE_0RC1RF_0RA0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B F E [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_16798_14 : ~halts (TM_from_str "1RB1RC_1RC1RE_1LD1LF_0LF0LE_0LC1RE_0LA0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LE_1RD1RF_0RF0RE_0RC1LE_0RA0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.
