(* SBC7_14758.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14758) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=11010 d1=11110 d1a=1 *)
Lemma sbc7_14758_00 : ~halts (TM_from_str "1RB0RD_1LC0LA_1RF0LD_1LE1RG_1LB0LE_---0RA_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RA_1LF0RD_1RE1LG_1RB0RE_---0LA_0RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [1] [0] [0;1;0] [0] [1;1;0;1;0] [1;1;1;1;0] [0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001111 d1=010111 d1a=- *)
Lemma sbc7_14758_01 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD0LB_1RE1RF_0RB0RD_0LA1LG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD0RB_1LE1LF_0LB0LD_0RA1RG_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C A [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14758_02 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_0LE0LE_0RF---_1RG1LF_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_0RE0RE_0LF---_1LG1RF_1RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14758_03 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_0LE1RG_1RF---_1LF0RD_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_0RE1LG_1LF---_1RF0LD_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14758_04 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RD_1LF0LG_1RA---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LD_1RF0RG_1LA---_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14758_05 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RD_1LF1LG_1RA---_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LD_1RF1RG_1LA---_0LB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14758_06 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RD_1LF1LG_1RE---_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LD_1RF1RG_1LE---_0LB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14758_07 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RD_1RC0LF_0LG1RE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LD_1LC0RF_0RG1LE_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14758_08 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RF_0RD---_1LB1RG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LF_0LD---_1RB1LG_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14758_09 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RF_1RC---_1LB1LG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LF_1LC---_1RB1RG_0RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14758_10 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RG_0RF---_1LA1RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LG_0LF---_1RA1LF_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14758_11 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LE0RA_1LC0RF_1RA1RB_1RG1RC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D C [1] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14758_12 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RA0LD_1LB1RE_0LE0RF_0RG---_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1LA0RD_1RB1LE_0RE0LF_0LG---_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14758_13 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RD0LB_0LA0RE_1RF0LD_1RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_14758_14 : ~halts (TM_from_str "1RB0RD_1LC0LC_1LA1RA_1LE0RF_1LC0LF_1LG0RE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B D [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.
