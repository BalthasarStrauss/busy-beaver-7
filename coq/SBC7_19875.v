(* SBC7_19875.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19875) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19875_00 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LA0LD_1LE0RC_1RE0RA_1LG---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0RA0RD_1RE0LC_1LE0LA_1RG---_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19875_01 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LA0LD_1LE1RB_1RE0RA_1LG---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0RA0RD_1RE1LB_1LE0LA_1RG---_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_19875_02 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LE1RD_1LG1RE_1LA1RC_---0LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0RE1LD_1RG1LE_1RA1LC_---0RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19875_03 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LF1LD_1LE---_0LB0LG_0RG1LE_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0RF1RD_1RE---_0RB0RG_0LG1RE_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19875_04 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LF1LD_1LE0LG_0LB0LD_0RF1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0RF1RD_1RE0RG_0RB0RD_0LF1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19875_05 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LF1LD_1LE0RF_1LF1LG_1RB0LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0RF1RD_1RE0LF_1RF1RG_1LB0RD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19875_06 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LF1LD_1LE1LG_0LB0LD_0RF1LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0RF1RD_1RE1RG_0RB0RD_0LF1RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19875_07 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA0LD_1LE1LA_1LC0LG_1RB---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA0RD_1RE1RA_1RC0RG_1LB---_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19875_08 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA0LD_1LE1RC_0RD0LG_0LG---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA0RD_1RE1LC_0LD0RG_0RG---_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19875_09 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA0LD_1LE1RC_0RD0RA_0LG---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA0RD_1RE1LC_0LD0LA_0RG---_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19875_10 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA1LD_1LE---_0LB0LG_1RB0RE_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA1RD_1RE---_0RB0RG_1LB0LE_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19875_11 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA1LD_1LE---_0LB0LG_1RB1LE_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA1RD_1RE---_0RB0RG_1LB1RE_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19875_12 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA1LD_1LE0LF_0LB0LD_0RG1LE_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA1RD_1RE0RF_0RB0RD_0LG1RE_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19875_13 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA1LD_1LE0LG_0LB0LD_0RF1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA1RD_1RE0RG_0RB0RD_0LF1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19875_14 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA1LD_1LE0LG_0LB0LD_1RA1RB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA1RD_1RE0RG_0RB0RD_1LA1LB_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
