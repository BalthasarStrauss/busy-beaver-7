(* SBC7_17360.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17360) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17360_00 : ~halts (TM_from_str "1RB0LC_0LA0LF_1LD0RE_1RC---_0RF1RE_1LF1LG_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RF_1RD0LE_1LC---_0LF1LE_1RF1RG_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17360_01 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD---_1LE0RG_0RF1LA_1RD1LC_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD---_1RE0LG_0LF1RA_1LD1RC_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_17360_02 : ~halts (TM_from_str "1RB0LC_0LA1LF_1LD1LA_1LE1LA_1RF0LA_1RC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RF_1RD1RA_1RE1RA_1LF0RA_1LC0LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D C [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17360_03 : ~halts (TM_from_str "1RB0LC_0LC0LD_1LA0RD_0RE1LF_1RC---_0LG0LF_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RD_1RA0LD_0LE1RF_1LC---_0RG0RF_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C C F [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17360_04 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0LF_1LA0LB_1LC1RB_0LG---_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0RF_1RA0RB_1RC1LB_0RG---_0LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17360_05 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LG_1LE0RG_0RC0LF_1LC0RA_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RG_1RE0LG_0LC0RF_1RC0LA_0RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_17360_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RD1RB_1LE0RC_1LF---_0LG0LD_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0LD1LB_1RE0LC_1RF---_0RG0RD_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G F [0] [0] [0] [0] [1;1;0] [1;1;1] [1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17360_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RG_1LA0LF_1RB0RE_0LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LG_1RA0RF_1LB0LE_0RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17360_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA0LF_1RB0RA_1RG---_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA0RF_1LB0LA_1LG---_0RG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17360_09 : ~halts (TM_from_str "1RB0LC_1LA1LF_1RD---_1LE0RG_1RA1LB_0LE0RG_0RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_1LD---_1RE0LG_1LA1RB_0RE0LG_0LB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A E [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17360_10 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RF1LD_1LE0LG_0LB0LD_1LC1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LF1RD_1RE0RG_0RB0RD_1RC1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17360_11 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LD1RC_0LF1LE_0RA0LD_1LG0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_1RD1LC_0RF1RE_0LA0RD_1RG0LD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17360_12 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LE1RB_1LC0RF_0RA1LF_0LA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_0RE1LB_1RC0LF_0LA1RF_0RA1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17360_13 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LA0LD_1LE1LB_0RB0LF_0RE1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RA0RD_1RE1RB_0LB0RF_0LE1LG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B A C [0] [0] [0;1;0] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17360_14 : ~halts (TM_from_str "1RB0LC_1LC1RF_0RA0LD_0LE---_1LB1LF_1RE0LG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0LA0RD_0RE---_1RB1RF_1LE0RG_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.
