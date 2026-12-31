(* SBC7_19978.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19978) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19978_00 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LE1LD_0LC---_1LF0LA_1RG1RG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0RE1RD_0RC---_1RF0RA_1LG1LG_0LB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E C [0] [0] [1;0;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19978_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RA0LD_0LE0LB_1RC0LC_1RA0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19978_02 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RA1LD_1RE0LG_0LD0LF_0LC1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0LA1RD_1LE0RG_0RD0RF_0RC1RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19978_03 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RC1LD_1LE1LA_0RD0LB_1RB0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0LC1RD_1RE1RA_0LD0RB_1LB0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19978_04 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RD0LC_0LB1LE_1RE0RA_1RA0LB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19978_05 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RD0LC_0LB1LE_1RE0RA_1RA0LC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19978_06 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RE0LD_0LC0LF_1LA1RE_0RE---_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0LE0RD_0RC0RF_1RA1LE_0LE---_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19978_07 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RE0LD_0LC0LF_1LA1RE_0RE---_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0LE0RD_0RC0RF_1RA1LE_0LE---_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19978_08 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RE0LD_0LC0LF_1LA1RE_0RE---_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0LE0RD_0RC0RF_1RA1LE_0LE---_1LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19978_09 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RE0LD_0LC0LF_1LA1RE_0RE---_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0LE0RD_0RC0RF_1RA1LE_0LE---_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19978_10 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LA1LD_1RC0LE_0RF---_0LD0RA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RA1RD_1LC0RE_0LF---_0RD0LA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [0;1] [0] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=1 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19978_11 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_0LE0RB_0RA---_1LA1RF_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD0RC_0RE0LB_0LA---_1RA1LF_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 1%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19978_12 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RD1LE_0LC1LA_1RB0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD0RC_1LD1RE_0RC1RA_1LB0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19978_13 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LC_---0RA_1RA1RG_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19978_14 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LC_1RC0RA_1RA1RE_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
