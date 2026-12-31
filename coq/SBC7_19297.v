(* SBC7_19297.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19297) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19297_00 : ~halts (TM_from_str "1RB1LA_0RC1RF_0LD0LG_1LE0LB_0RA1LC_0LF0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LF_0RD0RG_1RE0RB_0LA1RC_0RF0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19297_01 : ~halts (TM_from_str "1RB1LA_0RC1RF_1LD0RF_1LE0LG_0RD1LA_0RD0RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=101 d1=111 d1a=11 *)
Lemma sbc7_19297_02 : ~halts (TM_from_str "1RB1LA_0RC1RG_0RD0RB_0RE0LE_1LF---_1LC0LA_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1;1] [1] [1;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19297_03 : ~halts (TM_from_str "1RB1LA_1LA0LC_0LE0LD_0RE---_1RF1LG_0RG0LB_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA0RC_0RE0RD_0LE---_1LF1RG_0LG0RB_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19297_04 : ~halts (TM_from_str "1RB1LA_1LA0RC_---1RD_1LE0RC_1LF1RE_1LB1LG_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA0LC_---1LD_1RE0LC_1RF1LE_1RB1RG_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19297_05 : ~halts (TM_from_str "1RB1LA_1LA0RC_---1RD_1RE0RC_1LF0LC_1LB1LG_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA0LC_---1LD_1LE0LC_1RF0RC_1RB1RG_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19297_06 : ~halts (TM_from_str "1RB1LA_1LA0RC_0RE0RD_0LE---_1LF1RG_0LG0RB_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_19297_07 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LD0LC_0RE0LE_1LB1LF_1RG0RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1RC_1RD0RC_0LE0RE_1RB1RF_1LG0LA_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19297_08 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RE0RD_0RC1RC_0RF0LF_1LG---_0LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19297_09 : ~halts (TM_from_str "1RB1LA_1LB1RC_0LD1LD_0LF0RE_0RA1LC_1LE0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB1LC_0RD1RD_0RF0LE_0LA1RC_1RE0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19297_10 : ~halts (TM_from_str "1RB1LA_1LC0LC_0RC0LD_1RE1LF_0RF---_0LA0RG_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RC_0LC0RD_1LE1RF_0LF---_0RA0LG_1RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19297_11 : ~halts (TM_from_str "1RB1LA_1LC0LC_0RG0LD_1RE1LF_0RF---_0LA0RG_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RC_0LG0RD_1LE1RF_0LF---_0RA0LG_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19297_12 : ~halts (TM_from_str "1RB1LA_1LC0LC_1RD0LD_1RE1LF_0RF---_0LA0RG_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RC_1LD0RD_1LE1RF_0LF---_0RA0LG_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19297_13 : ~halts (TM_from_str "1RB1LA_1LC0LC_1RE0RD_1LB1RE_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RC_1LE0LD_1RB1LE_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19297_14 : ~halts (TM_from_str "1RB1LA_1LC0LD_1RA1LD_1LE0RE_1RF1LG_---0RA_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_1LA1RD_1RE0LE_1LF1RG_---0LA_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.
