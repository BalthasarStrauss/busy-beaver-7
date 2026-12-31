(* SBC7_15309.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15309) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_15309_00 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD1LD_0LE0RG_1LF0LD_0RA1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD1RD_0RE0LG_1RF0RD_0LA1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F F E [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15309_01 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LE0LD_1LE---_0RA0LB_1RG0LB_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15309_02 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0LG_0RA1LC_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0RG_0LA1RC_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_15309_03 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0RD_0RA0LB_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0LD_0LA0RB_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_15309_04 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0RF_0RA0LB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0LF_0LA0RB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_15309_05 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0RG_0RA0LB_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0LG_0LA0RB_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15309_06 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG1LD_0RE---_0LC0RF_0RA1LE_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG1RD_0LE---_0RC0LF_0LA1RE_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15309_07 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RA0LD_0LE1RC_0RB0LC_1RG---_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15309_08 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RA0LD_0LE1RC_0RB0LC_1RG---_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F E [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15309_09 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RA1LD_1LE0LG_0LB0LD_0LC1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LA1RD_1RE0RG_0RB0RD_0RC1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15309_10 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RA1LD_1LE0LG_0LB0LD_0LC1LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LA1RD_1RE0RG_0RB0RD_0RC1RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15309_11 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RA1LD_1LE1LG_0LB0LD_0LC1LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LA1RD_1RE1RG_0RB0RD_0RC1RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15309_12 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RA1LD_1LE1LG_0LB0LD_0LC1LC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LA1RD_1RE1RG_0RB0RD_0RC1RC_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15309_13 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RC0LD_1LE1LA_0RA0LG_1RE---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LC0RD_1RE1RA_0LA0RG_1LE---_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_15309_14 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RD1LB_0LE0LC_1LF---_1LG0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LD1RB_0RE0RC_1RF---_1RG0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G F E [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.
