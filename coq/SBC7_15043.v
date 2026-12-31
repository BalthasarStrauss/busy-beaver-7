(* SBC7_15043.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15043) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15043_00 : ~halts (TM_from_str "1RB0RF_1LC1LA_0RF0LD_1RE0LE_1RB0LA_0RG1RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_15043_01 : ~halts (TM_from_str "1RB0RF_1LC1LA_0RG1LD_1RC1LE_0LF1LA_0LD0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0LG1RD_1LC1RE_0RF1RA_0RD0RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15043_02 : ~halts (TM_from_str "1RB0RF_1LC1LA_1LD0LC_1RE0LA_---0RA_1RG1LD_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_1RD0RC_1LE0RA_---0LA_1LG1RD_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15043_03 : ~halts (TM_from_str "1RB0RF_1LC1LA_1LD0LC_1RE0LA_---0RA_1RG1LD_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_1RD0RC_1LE0RA_---0LA_1LG1RD_0LD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15043_04 : ~halts (TM_from_str "1RB0RF_1LC1LA_1LD0LC_1RE0LA_---0RA_1RG1LD_1RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_1RD0RC_1LE0RA_---0LA_1LG1RD_1LG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15043_05 : ~halts (TM_from_str "1RB0RF_1LC1LA_1LD0RD_0LE0RE_1RF1LG_0RC0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_1RD0LD_0RE0LE_1LF1RG_0LC0RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15043_06 : ~halts (TM_from_str "1RB0RF_1LC1LA_1RA0LD_0RE0LG_0LC0RA_---1RD_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15043_07 : ~halts (TM_from_str "1RB0RF_1LC1LA_1RA0LD_0RE1LG_0LC0RA_---1RD_0LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15043_08 : ~halts (TM_from_str "1RB0RF_1LC1LA_1RA0LD_0RE1RG_0LC0RA_0LG1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15043_09 : ~halts (TM_from_str "1RB0RF_1LC1LA_1RA0LD_1RE1LF_1RB0LG_0LE0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_1LA0RD_1LE1RF_1LB0RG_0RE0LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_15043_10 : ~halts (TM_from_str "1RB0RF_1LC1LA_1RD0LB_0LA1RE_1RF0RG_0RD0LD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15043_11 : ~halts (TM_from_str "1RB0RF_1LC1LA_1RD0LB_0LA1RE_1RF1RG_0RD0LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15043_12 : ~halts (TM_from_str "1RB0RF_1LC1LA_1RD0LC_0RE1LG_0LB1RA_---0RD_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15043_13 : ~halts (TM_from_str "1RB0RF_1LC1LA_1RD0LC_0RE1RA_0LB1RA_---0RG_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15043_14 : ~halts (TM_from_str "1RB0RF_1LC1LA_1RE0LD_1RE0LE_1RB0LA_0RG1RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
