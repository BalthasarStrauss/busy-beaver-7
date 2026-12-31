(* SBC7_15766.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15766) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15766_00 : ~halts (TM_from_str "1RB1LD_1LC---_1LA1RC_0RE0LA_1RG0LF_0LG---_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_1RA1LC_0LE0RA_1LG0RF_0RG---_1RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15766_01 : ~halts (TM_from_str "1RB1LD_1LC---_1LD1LB_0RE0LG_0RA0LF_1RD0LA_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_1RD1RB_0LE0RG_0LA0RF_1LD0RA_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15766_02 : ~halts (TM_from_str "1RB1LD_1LC---_1LE1RD_0RG0LE_1RF1LE_0RC1LD_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E G C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15766_03 : ~halts (TM_from_str "1RB1LD_1LC---_1RF0LD_1LE1LG_1RF1LC_1LA0RE_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_1LF0RD_1RE1RG_1LF1RC_1RA0LE_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15766_04 : ~halts (TM_from_str "1RB1LD_1LC---_1RG0RA_0LE1LC_0LF0RC_0RC0LB_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_1LG0LA_0RE1RC_0RF0LC_0LC0RB_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15766_05 : ~halts (TM_from_str "1RB1LD_1LC---_1RG0RA_0LE1LC_0LF0RE_0RC0LB_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_1LG0LA_0RE1RC_0RF0LE_0LC0RB_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15766_06 : ~halts (TM_from_str "1RB1LD_1LC0LA_---1RB_1LE0LG_1RF0LA_1RD0RF_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RA_---1LB_1RE0RG_1LF0RA_1LD0LF_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_15766_07 : ~halts (TM_from_str "1RB1LD_1LC0LA_0LD0LB_1RE0LF_1RF1RC_1LG0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RA_0RD0RB_1LE0RF_1LF1LC_1RG0LD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C B [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15766_08 : ~halts (TM_from_str "1RB1LD_1LC0LA_1LA0RC_1RE0LE_0LG0RF_0RB---_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RA_1RA0LC_1LE0RE_0RG0LF_0LB---_0LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15766_09 : ~halts (TM_from_str "1RB1LD_1LC0LB_---1LD_1LE0RB_1RF0RA_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15766_10 : ~halts (TM_from_str "1RB1LD_1LC0LB_---1LD_1LE0RB_1RF0RC_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15766_11 : ~halts (TM_from_str "1RB1LD_1LC0LB_1RF0RA_0LE---_1LB1RG_0RD0RE_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RB_1LF0LA_0RE---_1RB1LG_0LD0LE_0RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15766_12 : ~halts (TM_from_str "1RB1LD_1LC0LC_1LG1LD_0LE0LB_1RF0RE_0RC1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RC_1RG1RD_0RE0RB_1LF0LE_0LC1LF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15766_13 : ~halts (TM_from_str "1RB1LD_1LC0LC_1LG1LD_1LE0LB_0RE0RF_0RC1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RC_1RG1RD_1RE0RB_0LE0LF_0LC1LF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15766_14 : ~halts (TM_from_str "1RB1LD_1LC0LD_0LE0RA_0LE0RF_1RA0LA_1RG---_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
