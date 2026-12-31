(* SBC7_13350.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13350) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=011010 d1a=01 *)
Lemma sbc7_13350_00 : ~halts (TM_from_str "1RB0LB_1RC1LD_0LD0RG_0LF0RE_1LD1RA_0LA1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E C [0] [0] [1;0;0] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13350_01 : ~halts (TM_from_str "1RB0LB_1RC1LD_0RD---_0LE0RG_1RF0LG_1LA---_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RD_0LD---_0RE0LG_1LF0RG_1RA---_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_13350_02 : ~halts (TM_from_str "1RB0LB_1RC1LD_0RD0LC_0LE0RA_1LF---_1LC1LG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RD_0LD0RC_0RE0LA_1RF---_1RC1RG_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C B [1] [0] [0] [0] [0;1;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_13350_03 : ~halts (TM_from_str "1RB0LB_1RC1LD_0RD0LC_0LE0RA_1LF---_1LC1LG_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RD_0LD0RC_0RE0LA_1RF---_1RC1RG_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C B [1] [0] [0] [0] [0;1;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13350_04 : ~halts (TM_from_str "1RB0LB_1RC1LD_0RD0LE_1LE0RF_0LB0LA_0LB1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RD_0LD0RE_1RE0LF_0RB0RA_0RB1LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13350_05 : ~halts (TM_from_str "1RB0LB_1RC1LD_0RD0LF_1LE0RE_0LB1RC_0LA0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RD_0LD0RF_1RE0LE_0RB1LC_0RA0RG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13350_06 : ~halts (TM_from_str "1RB0LB_1RC1LD_0RD1LA_1LE0RF_0LB0LG_0LB1RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RD_0LD1RA_1RE0LF_0RB0RG_0RB1LC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13350_07 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LB0RE_1LG0RC_0LC1RF_0RG---_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G G B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13350_08 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LD1LE_0LA0RB_0LD0RF_---1RG_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13350_09 : ~halts (TM_from_str "1RB0LB_1RC1LE_0RD---_1LE1RF_0LB1RA_0RG0LB_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13350_10 : ~halts (TM_from_str "1RB0LB_1RC1LE_0RD---_1LE1RF_0LB1RA_0RG1RD_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13350_11 : ~halts (TM_from_str "1RB0LB_1RC1LE_0RD---_1LE1RF_0LF1RA_0RG1RD_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13350_12 : ~halts (TM_from_str "1RB0LB_1RC1LE_0RD0LE_1LE1RF_0LB1RA_0RG---_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13350_13 : ~halts (TM_from_str "1RB0LB_1RC1LE_0RD1LF_1LE1RG_0LB0RC_1RA---_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13350_14 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0LE_---0LA_1RG0RF_1RA0RG_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
