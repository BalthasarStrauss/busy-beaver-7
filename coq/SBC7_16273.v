(* SBC7_16273.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16273) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16273_00 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_1LG0RB_0LF---_1LB0LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_1RG0LB_0RF---_1RB0RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16273_01 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LG1RD_0LA0LE_0RB0LF_0LG---_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RG1LD_0RA0RE_0LB0RF_0RG---_1LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16273_02 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LG1RD_0RB0LA_1RE0LF_---0LG_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RG1LD_0LB0RA_1LE0RF_---0RG_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_16273_03 : ~halts (TM_from_str "1RB1LE_1LC0RC_0RD1LA_1LD1LA_0LB0LF_1LE0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0LD1RA_1RD1RA_0RB0RF_1RE0RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_16273_04 : ~halts (TM_from_str "1RB1LE_1LC0RC_0RD1RB_1LE1RA_0LF1RG_0LA1LB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;1;0;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16273_05 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RB1RD_0LD0RE_0LF0LG_1LA0LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_1LB1LD_0RD0LE_0RF0RG_1RA0RB_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16273_06 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RD1LA_1LD1LB_0LB0LF_1LE0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_1LD1RA_1RD1RB_0RB0RF_1RE0RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C C E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16273_07 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RD1LA_1LD1LB_0LB0LF_1LE0LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_1LD1RA_1RD1RB_0RB0RF_1RE0RG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C C E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16273_08 : ~halts (TM_from_str "1RB1LE_1LC0RD_---1RD_1RF1LA_0LF0LG_1LG1LB_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_---1LD_1LF1RA_0RF0RG_1RG1RB_1RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16273_09 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1LA_0RB1LA_---1LF_0LB0LG_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1RA_0LB1RA_---1RF_0RB0RG_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16273_10 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1LA_0RB1LA_---1LF_0LB0LG_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1RA_0LB1RA_---1RF_0RB0RG_1LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16273_11 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1LA_0RB1LA_0LG0LF_1LA0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1RA_0LB1RA_0RG0RF_1RA0RC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16273_12 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1LA_0RB1LA_1LG0LF_0RE0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1RA_0LB1RA_1RG0RF_0LE0RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16273_13 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1LA_0RB1LA_1LG0LF_1LA0LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1RA_0LB1RA_1RG0RF_1RA0RC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16273_14 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1LA_0RB1LA_1LG0LF_1LA0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1RA_0LB1RA_1RG0RF_1RA0RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
