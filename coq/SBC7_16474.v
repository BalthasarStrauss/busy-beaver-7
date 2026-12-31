(* SBC7_16474.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16474) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16474_00 : ~halts (TM_from_str "1RB1LF_1RC1LF_0RD0LG_1LE0RG_0LA---_0LC0LE_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RF_0LD0RG_1RE0LG_0RA---_0RC0RE_0RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16474_01 : ~halts (TM_from_str "1RB1LF_1RC1LF_0RD0LG_1LE1RC_0LA---_0LC1LE_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RF_0LD0RG_1RE1LC_0RA---_0RC1RE_0RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_16474_02 : ~halts (TM_from_str "1RB1LF_1RC1LF_0RD0RB_1LE0RA_0LF---_0RG0LA_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [1] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16474_03 : ~halts (TM_from_str "1RB1LF_1RC1LG_0LD0RF_1LB0RE_0RC0LD_1RD---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_16474_04 : ~halts (TM_from_str "1RB1LF_1RC1LG_0LD1LG_0LA0RE_1LD0LC_1LE1RB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RG_0RD1RG_0RA0LE_1RD0RC_1RE1LB_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16474_05 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD---_1LE0RF_0RA0LF_0LB0RF_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RG_0LD---_1RE0LF_0LA0RF_0RB0LF_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16474_06 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD---_1LE0RF_0RA0LF_0LB1RC_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RG_0LD---_1RE0LF_0LA0RF_0RB1LC_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16474_07 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD---_1LE0RF_0RA0LF_0LB1RC_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RG_0LD---_1RE0LF_0LA0RF_0RB1LC_0RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_16474_08 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD0LC_0LE0RA_1LA0RD_1RE1LB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RG_0LD0RC_0RE0LA_1RA0LD_1LE1RB_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C B [1] [0] [0] [0] [0;1;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_16474_09 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD0RB_1LE0RA_0LF0LD_1RB0LA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [1] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16474_10 : ~halts (TM_from_str "1RB1LF_1RC1LG_1LD0LF_0LE0RE_0LA1RE_1LB0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RG_1RD0RF_0RE0LE_0RA1LE_1RB0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16474_11 : ~halts (TM_from_str "1RB1LF_1RC1LG_1LD0LF_0LG0RE_0LA1RE_1LB0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RG_1RD0RF_0RG0LE_0RA1LE_1RB0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16474_12 : ~halts (TM_from_str "1RB1LF_1RC1LG_1LD0RA_0LF0LE_---0LC_1RF0RC_0LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16474_13 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD0RE_1LC---_0RG0LF_1RG1LF_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16474_14 : ~halts (TM_from_str "1RB1LF_1RC1RB_0LD1RE_0RE0LC_1LA0RA_1RF0RG_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B C [0] [1] [1;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1;1] 15000%N. Qed.
