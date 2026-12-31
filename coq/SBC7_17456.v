(* SBC7_17456.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17456) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17456_00 : ~halts (TM_from_str "1RB---_1LC1LF_1LA0LD_0LE1LB_0LB0LB_1LE0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RA0RD_0RE1RB_0RB0RB_1RE0LG_1LF1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17456_01 : ~halts (TM_from_str "1RB---_1LC1LF_1LA0LD_0LE1LG_0LB0LB_1LE0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RA0RD_0RE1RG_0RB0RB_1RE0LG_1LF1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17456_02 : ~halts (TM_from_str "1RB---_1LC1LF_1LA0LD_0RE0RB_1RB0RG_0LG1LD_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RA0RD_0LE0LB_1LB0LG_0RG1RD_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17456_03 : ~halts (TM_from_str "1RB---_1LC1LF_1LA1RD_0LE1RE_1LB0RG_0LD0RD_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RA1LD_0RE1LE_1RB0LG_0RD0LD_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17456_04 : ~halts (TM_from_str "1RB---_1LC1LG_0LF0RD_0LA1RE_0RB0LC_1LD1LA_1RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RF0LD_0RA1LE_0LB0RC_1RD1RA_1LE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_17456_05 : ~halts (TM_from_str "1RB---_1LC1LG_0RD0RD_0RG0RE_0LF1LA_1LB0LE_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0LD0LD_0LG0LE_0RF1RA_1RB0RE_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G F E [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17456_06 : ~halts (TM_from_str "1RB---_1LC1LG_1LD0RD_0LA1RE_1LF0RD_1LB1RF_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RD0LD_0RA1LE_1RF0LD_1RB1LF_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17456_07 : ~halts (TM_from_str "1RB---_1LC1LG_1LE0RD_0LA1RC_0LF1RE_1LD1RG_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RE0LD_0RA1LC_0RF1LE_1RD1LG_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17456_08 : ~halts (TM_from_str "1RB---_1LC1RA_0LE1RD_0LG0RB_1RC0LF_1RG1LD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RE1LD_0RG0LB_1LC0RF_1LG1RD_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17456_09 : ~halts (TM_from_str "1RB---_1LC1RB_1LA1LD_0LE0RG_0RF0LG_1LG1LA_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RA1RD_0RE0LG_0LF0RG_1RG1RA_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17456_10 : ~halts (TM_from_str "1RB---_1LC1RB_1LE1RD_0LA0RB_1RB1LF_0LE0LG_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RE1LD_0RA0LB_1LB1RF_0RE0RG_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17456_11 : ~halts (TM_from_str "1RB---_1LC1RB_1LF0LD_0RE1RG_0LC1LA_0RG0LE_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RF0RD_0LE1LG_0RC1RA_0LG0RE_0LB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17456_12 : ~halts (TM_from_str "1RB---_1LC1RC_1LD0RB_0LA1RE_1LF1RE_1LC1LG_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LC_1RD0LB_0RA1LE_1RF1LE_1RC1RG_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17456_13 : ~halts (TM_from_str "1RB---_1LC1RD_0LA0RB_1LE0RG_1RF1LE_1LC0LG_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0RA0LB_1RE0LG_1LF1RE_1RC0RG_0RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17456_14 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1LA1LG_0RF0RF_1RB1RC_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_1RA1RG_0LF0LF_1LB1LC_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.
