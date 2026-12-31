(* SBC7_17829.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17829) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17829_00 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RF1LD_0LE1LG_1LA1LA_1RB1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_0LF1RD_0RE1RG_1RA1RA_1LB1LF_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17829_01 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD1RA_1RG1LE_1LF---_1RB0LB_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RD1LA_1LG1RE_1RF---_1LB0RB_0LB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E B [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17829_02 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RG1LD_1LA1LF_1RB1RE_0LB0LA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0LG1RD_1RA1RF_1LB1LE_0RB0RA_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17829_03 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LD0LD_1LE1LE_1LA0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0RD0RD_1RE1RE_1RA0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17829_04 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LE1LD_1LB1LG_0RA---_1RB1RF_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0RE1RD_1RB1RG_0LA---_1LB1LF_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17829_05 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RB1LD_1LE0LG_0LB1RF_1RB1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LB1RD_1RE0RG_0RB1LF_1LB1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17829_06 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RD1LD_1LE0LC_1LA0RA_---0RG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LD1RD_1RE0RC_1RA0LA_---0LG_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17829_07 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RG1LD_0LE0LB_1LA0LE_0RG---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LG1RD_0RE0RB_1RA0RE_0LG---_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17829_08 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LF0LD_1LE1LC_1LA0LG_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RF0RD_1RE1RC_1RA0RG_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17829_09 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LG1LD_1LE1LC_1LA0RA_---0RG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RG1RD_1RE1RC_1RA0LA_---0LG_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17829_10 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RB0LD_1LE1LB_1LC0LG_1RB0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LB0RD_1RE1RB_1RC0RG_1LB0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17829_11 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RB1LD_0LE0LB_1LA0LE_0RG---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LB1RD_0RE0RB_1RA0RE_0LG---_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17829_12 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LA0RD_0LC1LE_1LF0LB_1LC---_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1RA0LD_0RC1RE_1RF0RB_1RC---_0LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17829_13 : ~halts (TM_from_str "1RB0LD_1LC1LC_0RE1LD_1LB1LA_1LG0RF_---1RE_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RC_0LE1RD_1RB1RA_1RG0LF_---1LE_1RD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G A D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17829_14 : ~halts (TM_from_str "1RB0LD_1LC1LD_0LA0RB_0LE0RF_1LF1LC_1LG1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_0RA0LB_0RE0LF_1RF1RC_1RG1LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
