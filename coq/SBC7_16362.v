(* SBC7_16362.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16362) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16362_00 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA1LD_0LB1RD_1RC0LG_1LE---_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA1RD_0RB1LD_1LC0RG_1RE---_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16362_01 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1RC_0RF0LE_1RA0LC_---0LG_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16362_02 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LE1RD_0RC1RE_0LA---_0LG0RB_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RE1LD_0LC1LE_0RA---_0RG0LB_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16362_03 : ~halts (TM_from_str "1RB1LF_0LC0RF_---1RD_1LE0LB_1RA0LD_0RG1RG_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16362_04 : ~halts (TM_from_str "1RB1LF_0LC0RF_0LA1RD_0RE0RA_1LC1RA_0LA0RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16362_05 : ~halts (TM_from_str "1RB1LF_0LC0RF_0LF0RD_0RE0LB_1LC1LG_1RD1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LF_0RF0LD_0LE0RB_1RC1RG_1LD1RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16362_06 : ~halts (TM_from_str "1RB1LF_0LC0RF_0RD0RC_0LE0RF_1LA0RA_0RG---_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16362_07 : ~halts (TM_from_str "1RB1LF_0LC0RF_1LA0LD_1LE---_0LF0LB_1LC0RG_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LF_1RA0RD_1RE---_0RF0RB_1RC0LG_1LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16362_08 : ~halts (TM_from_str "1RB1LF_0LC0RF_1LD0RD_1RE0LF_1LA0RF_1LC0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LF_1RD0LD_1LE0RF_1RA0LF_1RC0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16362_09 : ~halts (TM_from_str "1RB1LF_0LC0RF_1LE0RD_0RB0LC_1RB1LG_1RC---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16362_10 : ~halts (TM_from_str "1RB1LF_0LC0RF_1LE1RD_0RC1LB_0LA---_0LG1RD_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LF_1RE1LD_0LC1RB_0RA---_0RG1LD_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_16362_11 : ~halts (TM_from_str "1RB1LF_0LC0RG_0LA1RD_0RE0LB_0RF0LC_1LG0RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LG_0RA1LD_0LE0RB_0LF0RC_1RG0LC_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A D [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16362_12 : ~halts (TM_from_str "1RB1LF_0LC0RG_0RB1RD_1RE---_1LA0LG_0LE0LA_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LG_0LB1LD_1LE---_1RA0RG_0RE0RA_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_16362_13 : ~halts (TM_from_str "1RB1LF_0LC0RG_0RD0RB_1RE1RC_1LA0LA_1LE1LF_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D G [1] [0] [1] [0] [0;0;1;0] [0;1;1;0] [1;1;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16362_14 : ~halts (TM_from_str "1RB1LF_0LC0RG_0RD1RC_1LE1RA_0RA0LB_0LA0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
