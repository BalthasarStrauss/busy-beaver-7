(* SBC7_19798.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19798) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_19798_00 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD0RE_1LE---_1LF0RG_1LB0LF_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RA_0LD0LE_1RE---_1RF0LG_1RB0RF_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [0] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_19798_01 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD0RF_1LE1RA_0LB0LG_0RE---_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_19798_02 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD0RF_1LE1RA_0LB0LG_1RC---_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_19798_03 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD0RF_1LE1RA_0LB0LG_1RC---_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19798_04 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD1LF_1LE1RA_0LB0RG_0RE0RF_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_19798_05 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0LB_0LA0RD_1LF1LB_1LG---_1LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RA_1LD0RB_0RA0LD_1RF1RB_1RG---_1RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A B [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_19798_06 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0LB_0LA0RD_1LG1LF_---0LA_1LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RA_1LD0RB_0RA0LD_1RG1RF_---0RA_1RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19798_07 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0LG_1LB1RC_1LC0LF_1RC0LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RA_1LD0RG_1RB1LC_1RC0RF_1LC0RB_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19798_08 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0RE_0LC---_1LF1RG_1LB0LF_1RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RA_1LD0LE_0RC---_1RF1LG_1RB0RF_1LC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19798_09 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD1LG_1LE0RB_1RF0LE_0LA0RC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19798_10 : ~halts (TM_from_str "1RB1LE_1RC0LC_0RD1LE_1LE1RF_0LB0RG_0RE0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19798_11 : ~halts (TM_from_str "1RB1LE_1RC0LC_0RD1LF_1LE1RB_0LB0RG_0RA0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19798_12 : ~halts (TM_from_str "1RB1LE_1RC0LC_0RD1RF_1LE1RB_0LB0RF_0LA0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19798_13 : ~halts (TM_from_str "1RB1LE_1RC0LC_0RD1RF_1LE1RB_0LB0RG_0LA---_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19798_14 : ~halts (TM_from_str "1RB1LE_1RC0LC_0RD1RF_1LE1RB_0LB0RG_0LA---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
