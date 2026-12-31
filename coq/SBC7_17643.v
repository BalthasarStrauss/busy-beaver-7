(* SBC7_17643.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17643) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17643_00 : ~halts (TM_from_str "1RB0LC_0LA0RF_0RD---_1LE1LD_1RB0LG_1LG0RA_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LF_0LD---_1RE1RD_1LB0RG_1RG0LA_1RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17643_01 : ~halts (TM_from_str "1RB0LC_0LA1LD_0RD---_0RE0LB_1RF0LG_1RG0RE_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RD_0LD---_0LE0RB_1LF0RG_1LG0LE_1RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17643_02 : ~halts (TM_from_str "1RB0LC_0LA1LD_1LD1LE_0RC1LB_1RF0RG_---1RC_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RD_1RD1RE_0LC1RB_1LF0LG_---1LC_1RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17643_03 : ~halts (TM_from_str "1RB0LC_0LA1LE_0LD1RF_1RE1LB_1RA---_0RG1RC_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RE_0RD1LF_1LE1RB_1LA---_0LG1LC_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17643_04 : ~halts (TM_from_str "1RB0LC_0LA1LE_1LD1LD_1LA0LB_---1RF_1LA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RE_1RD1RD_1RA0RB_---1LF_1RA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17643_05 : ~halts (TM_from_str "1RB0LC_0LA1RF_1LD1LE_0RC0LB_1LA1LF_---1RG_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LF_1RD1RE_0LC0RB_1RA1RF_---1LG_1LE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17643_06 : ~halts (TM_from_str "1RB0LC_0LA1RF_1RD1LF_1RE0LB_1LB0RG_0LD0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LF_1LD1RF_1LE0RB_1RB0LG_0RD0LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A D [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17643_07 : ~halts (TM_from_str "1RB0LC_0LC---_1LD1RD_1LE0LE_0LA0RF_0RB1RG_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC---_1RD1LD_1RE0RE_0RA0LF_0LB1LG_1RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=110 d1a=- *)
Lemma sbc7_17643_08 : ~halts (TM_from_str "1RB0LC_0LC0LA_1RC1LD_0LB0RE_1RD1RF_1LC0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RA_1LC1RD_0RB0LE_1LD1LF_1RC0LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B D [0] [0] [0] [0] [1;0;0] [1;1;0] [0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17643_09 : ~halts (TM_from_str "1RB0LC_0LC0LD_1LA0RD_0RE1LF_1RC---_0LG0LF_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RD_1RA0LD_0LE1RF_1LC---_0RG0RF_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C C F [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17643_10 : ~halts (TM_from_str "1RB0LC_0LC0RG_0RA0LD_1LE---_1LF0LB_1LC0RG_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LG_0LA0RD_1RE---_1RF0RB_1RC0LG_1LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17643_11 : ~halts (TM_from_str "1RB0LC_0LC1LA_1LD0RD_1RE0LF_1LA1RB_0LA1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RA_1RD0LD_1LE0RF_1RA1LB_0RA1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17643_12 : ~halts (TM_from_str "1RB0LC_0LC1LA_1RA1LD_1LE0RE_0LB1RF_0RD0RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RA_1LA1RD_1RE0LE_0RB1LF_0LD0LG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17643_13 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RE_1RC1LF_1LC0LA_0RF1LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LE_1LC1RF_1RC0RA_0LF1RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17643_14 : ~halts (TM_from_str "1RB0LC_0RC---_1LD1LE_0RC0LG_1RF0LB_1LA0RE_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_1RD1RE_0LC0RG_1LF0RB_1RA0LE_0RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
