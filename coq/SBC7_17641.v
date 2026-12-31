(* SBC7_17641.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17641) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=100111 d1=111111 d1a=11 *)
Lemma sbc7_17641_00 : ~halts (TM_from_str "1RB0LB_0RC1LD_1RD1RE_1LB1LF_0RA0RF_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RD_1LD1LE_1RB1RF_0LA0LF_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [1;1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110011 d1=111111 d1a=111 *)
Lemma sbc7_17641_01 : ~halts (TM_from_str "1RB0LB_0RC1LD_1RD1RE_1LB1LF_0RG0RF_0LA0RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RD_1LD1LE_1RB1RF_0LG0LF_0RA0LD_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D B [0] [1] [1;0;1] [1] [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17641_02 : ~halts (TM_from_str "1RB0LB_0RC1LF_1RD0LG_1RE---_1LA1RG_0LC0RF_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RF_1LD0RG_1LE---_1RA1LG_0RC0LF_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17641_03 : ~halts (TM_from_str "1RB0LB_1LA0LC_1RE0LD_0RC1LE_0RF---_0RG0LA_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0RC_1LE0RD_0LC1RE_0LF---_0LG0RA_1RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G A B [0] [1] [0;1;0] [1] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17641_04 : ~halts (TM_from_str "1RB0LB_1LB0LC_1LD1LF_0RE1LE_0LA0LF_1RG0RD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RB0RC_1RD1RF_0LE1RE_0RA0RF_1LG0LD_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_17641_05 : ~halts (TM_from_str "1RB0LB_1LB1RC_1RE1LD_0LF0LC_0RB0LA_---0LG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RB1LC_1LE1RD_0RF0RC_0LB0RA_---0RG_0RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_17641_06 : ~halts (TM_from_str "1RB0LB_1LB1RC_1RE1LD_0LF0LC_0RB0RB_---0LG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RB1LC_1LE1RD_0RF0RC_0LB0LB_---0RG_0RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17641_07 : ~halts (TM_from_str "1RB0LB_1LC0LD_1LE1RD_1LF1RE_0RC1LG_---0LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RD_1RE1LD_1RF1LE_0LC1RG_---0RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_17641_08 : ~halts (TM_from_str "1RB0LB_1LC0RC_1RF0LD_1LE0LG_0LC1LB_0RB0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LC_1LF0RD_1RE0RG_0RC1RB_0LB0LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_17641_09 : ~halts (TM_from_str "1RB0LB_1LC0RC_1RF0LD_1LE1LE_0LC1LB_0RG0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LC_1LF0RD_1RE1RE_0RC1RB_0LG0LA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_17641_10 : ~halts (TM_from_str "1RB0LB_1LC0RC_1RF0LD_1LE1LE_0LC1LG_0RB0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LC_1LF0RD_1RE1RE_0RC1RG_0LB0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17641_11 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA1LC_0RG1RE_0LB0RF_1LB1RB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA1RC_0LG1LE_0RB0LF_1RB1LB_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17641_12 : ~halts (TM_from_str "1RB0LB_1LC0RE_---1LD_1LE1LG_1RB1LF_1RB0LD_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_---1RD_1RE1RG_1LB1RF_1LB0RD_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17641_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RE0LD_0LC0LF_1RA1LG_1LG---_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0LE0RD_0RC0RF_1LA1RG_1RG---_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F D [1] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17641_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_0LE0RF_1RD0LF_1RA1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE1RD_0RE0LF_1LD0RF_1LA1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B E [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.
