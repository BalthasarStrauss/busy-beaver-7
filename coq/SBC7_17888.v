(* SBC7_17888.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17888) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17888_00 : ~halts (TM_from_str "1RB0RC_1LA0RD_0RD1RC_1LD1LE_0LA0LF_0LB0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LD_0LD1LC_1RD1RE_0RA0RF_0RB0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17888_01 : ~halts (TM_from_str "1RB0RC_1LA0RD_0RD1RC_1LE1LF_1LD---_0LA0LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LD_0LD1LC_1RE1RF_1RD---_0RA0RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_17888_02 : ~halts (TM_from_str "1RB0RC_1LA0RG_0LD1LC_1LE---_0LF0LF_0LB1RD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LG_0RD1RC_1RE---_0RF0RF_0RB1LD_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17888_03 : ~halts (TM_from_str "1RB0RC_1LA0RG_1RG1LD_0LE---_0LF1LC_1RA0LB_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LG_1LG1RD_0RE---_0RF1RC_1LA0RB_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17888_04 : ~halts (TM_from_str "1RB0RC_1LA1LC_0LD1RD_0RE0LF_1LF0LA_0LB0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_0RD1LD_0LE0RF_1RF0RA_0RB0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17888_05 : ~halts (TM_from_str "1RB0RC_1LA1LC_0LE1LD_1RE---_0RG0LF_0LB0RD_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_0RE1RD_1LE---_0LG0RF_0RB0LD_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17888_06 : ~halts (TM_from_str "1RB0RC_1LA1LC_0RF1RD_1LE0RA_1LB0LC_0LG1LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_0LF1LD_1RE0LA_1RB0RC_0RG1RF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17888_07 : ~halts (TM_from_str "1RB0RC_1LA1LC_0RG1RD_1LE0RA_1LB0LF_0LE---_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_0LG1LD_1RE0LA_1RB0RF_0RE---_0RF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17888_08 : ~halts (TM_from_str "1RB0RC_1LA1LC_1RG1RD_1LE0RA_1LB0LF_0LE---_1LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_1LG1LD_1RE0LA_1RB0RF_0RE---_1RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17888_09 : ~halts (TM_from_str "1RB0RC_1LA1LD_0RD1LC_0LG1RE_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RD_0LD1RC_0RG1LE_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17888_10 : ~halts (TM_from_str "1RB0RC_1LA1LD_0RD1RC_0LE1LG_1RF---_1LB0LD_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RD_0LD1LC_0RE1RG_1LF---_1RB0RD_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17888_11 : ~halts (TM_from_str "1RB0RC_1LA1LD_0RD1RC_1LD1LE_0LA0LF_1LB0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RD_0LD1LC_1RD1RE_0RA0RF_1RB0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17888_12 : ~halts (TM_from_str "1RB0RC_1LA1LD_0RD1RC_1LE1LF_1LD---_0LA0LG_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RD_0LD1LC_1RE1RF_1RD---_0RA0RG_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_17888_13 : ~halts (TM_from_str "1RB0RC_1LA1LD_1RA1RD_1LE0LF_0RA1LD_1LG1LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RD_1LA1LD_1RE0RF_0LA1RD_1RG1RC_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D F [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17888_14 : ~halts (TM_from_str "1RB0RC_1LA1LE_0LG1LD_0RE---_1RG1RF_1LG0RA_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_0RG1RD_0LE---_1LG1LF_1RG0LA_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.
