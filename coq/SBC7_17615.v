(* SBC7_17615.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17615) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17615_00 : ~halts (TM_from_str "1RB0LF_1RC0LG_0RD1LA_0RE0LB_1LB0LB_1LC1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RG_0LD1RA_0LE0RB_1RB0RB_1RC1RD_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17615_01 : ~halts (TM_from_str "1RB0LF_1RC0RE_0LD0RC_1LA0LC_0RF---_1LE1RG_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_0RD0LC_1RA0RC_0LF---_1RE1LG_1RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17615_02 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LC1LD_1LA1LD_0RA1RB_0LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RC1RD_1RA1RD_0LA1LB_0RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17615_03 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1LE_1LA1LD_0RA1RB_0LD0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1RE_1RA1RD_0LA1LB_0RD0RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17615_04 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RE_1LA1LD_1LB1RB_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LE_1RA1RD_1RB1LB_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=- *)
Lemma sbc7_17615_05 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD---_0RA1LE_1LA1LC_0LE0RC_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD---_0LA1RE_1RA1RC_0RE0LC_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=- *)
Lemma sbc7_17615_06 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD---_1RA1LE_1LA1LC_0LE0LE_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD---_1LA1RE_1RA1RC_0RE0RE_0LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17615_07 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RE_1LE0LG_0LB0RF_1LD0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0LE_1RE0RG_0RB0LF_1RD0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17615_08 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0RD_1LE1RB_0LA0LA_1LA1LD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RG_0LD0LD_1RE1LB_0RA0RA_1RA1RD_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F A [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17615_09 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD1RD_1LE1LB_0LA0RA_0LE1LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RG_0LD1LD_1RE1RB_0RA0LA_0RE1RF_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [1;0;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17615_10 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RB_0LE0LE_1LA1LC_0LD0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LB_0RE0RE_1RA1RC_0RD0RG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_17615_11 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RA_0LE0LG_1LA---_1LD1LF_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0LA_0RE0RG_1RA---_1RD1RF_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17615_12 : ~halts (TM_from_str "1RB0LG_0LC---_1RD0RC_0RE1RC_1LF1LC_1LG1LA_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1LD0LC_0LE1LC_1RF1RC_1RG1RA_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17615_13 : ~halts (TM_from_str "1RB0LG_0LC0LE_1LB0RD_1RC0RB_1LF0LA_1RC1LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_1RB0LD_1LC0LB_1RF0RA_1LC1RA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17615_14 : ~halts (TM_from_str "1RB0LG_0LC0RA_0LE1LD_0RE1LG_1RA0RF_0LE0LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LA_0RE1RD_0LE1RG_1LA0LF_0RE0RB_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.
