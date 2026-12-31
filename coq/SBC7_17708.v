(* SBC7_17708.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17708) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17708_00 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LE_0LA0RE_1LF---_1RG0RF_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RE_0RA0LE_1RF---_1LG0LF_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17708_01 : ~halts (TM_from_str "1RB0LC_1LA0LE_0RD0RE_1LE1RC_0LF1RC_1LC1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RE_0LD0LE_1RE1LC_0RF1LC_1RC1RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17708_02 : ~halts (TM_from_str "1RB0LC_1LA0RA_1RD---_1RE1LF_1LD1LB_0LB1LG_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LA_1LD---_1LE1RF_1RD1RB_0RB1RG_1LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F G [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17708_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD0LC_1RE1RE_1RB1LF_---0LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RD0RC_1LE1LE_1LB1RF_---0RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17708_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD0LC_1RE1RE_1RB1LF_---0LG_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RD0RC_1LE1LE_1LB1RF_---0RG_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17708_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD0RD_0RE0LG_1RC0LF_0LD---_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RD0LD_0LE0RG_1LC0RF_0RD---_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G C [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17708_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LF_0RE0LG_1RC0LF_0LD1RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RD1RF_0LE0RG_1LC0RF_0RD1LB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G C [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17708_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA1LD_1LE1LF_1LA0LE_0RG---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA1RD_1RE1RF_1RA0RE_0LG---_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_17708_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA1LE_0LC0RG_1LB0LF_---0LC_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA1RE_0RC0LG_1RB0RF_---0RC_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17708_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD---_1LE0LE_0LF1LG_0RA1LF_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD---_1RE0RE_0RF1RG_0LA1RF_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17708_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RG_1LA0LF_1RB0RA_0LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LG_1RA0RF_1LB0LA_0RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17708_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA0LF_0RF0RA_0LA0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA0RF_0LF0LA_0RA0LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F F C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17708_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA0LF_0RF0RA_0LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA0RF_0LF0LA_0RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17708_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA0LF_1RB0RE_0LG---_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA0RF_1LB0LE_0RG---_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17708_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA0LF_1RB0RE_0LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA0RF_1LB0LE_0RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
