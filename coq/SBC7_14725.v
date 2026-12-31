(* SBC7_14725.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14725) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14725_00 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD0LD_0RE0RG_1LF1RC_0RB0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14725_01 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_0RE1RF_---1LC_0RG0RA_1LB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14725_02 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_1RE1LF_1LG1RF_0RE0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14725_03 : ~halts (TM_from_str "1RB0RD_0LC1LC_0RF0LD_0LE1RG_1RC1LB_1LD0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RC_0LF0RD_0RE1LG_1LC1RB_1RD0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14725_04 : ~halts (TM_from_str "1RB0RD_0LC1LC_1RD1LB_0RE0LG_1RA1RF_0RA---_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14725_05 : ~halts (TM_from_str "1RB0RD_0LC1LD_0RF0LD_0LE1LG_1RC1LB_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RD_0LF0RD_0RE1RG_1LC1RB_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14725_06 : ~halts (TM_from_str "1RB0RD_0LC1LD_1RE1RD_0LB1RA_0RF---_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14725_07 : ~halts (TM_from_str "1RB0RD_0LC1LE_0LF0RD_1LE1RF_0LC1RG_1RF1RE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14725_08 : ~halts (TM_from_str "1RB0RD_0LC1LE_1RD1LB_0RE0RA_0LA1RF_0RA0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14725_09 : ~halts (TM_from_str "1RB0RD_0LC1LE_1RD1LB_0RE1RG_0LA1RF_0RA0LC_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14725_10 : ~halts (TM_from_str "1RB0RD_0LC1LE_1RD1LB_0RE1RG_0LA1RF_0RA0LF_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_14725_11 : ~halts (TM_from_str "1RB0RD_0LC1LE_1RD1LC_0RF0LB_1RA0LF_0LG0LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RE_1LD1RC_0LF0RB_1LA0RF_0RG0RA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A C [0] [0] [0;1;1] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14725_12 : ~halts (TM_from_str "1RB0RD_0LC1LF_0LE0RD_1LB1RE_1RE1RF_0LA1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14725_13 : ~halts (TM_from_str "1RB0RD_0LC1LF_0LE0RD_1LB1RE_1RE1RF_0LC1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14725_14 : ~halts (TM_from_str "1RB0RD_0LC1LF_0RF1LD_1LE0RF_0LC0LB_1LG0RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RF_0LF1RD_1RE0LF_0RC0RB_1RG0LB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
