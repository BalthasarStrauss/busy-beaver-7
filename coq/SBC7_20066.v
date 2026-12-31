(* SBC7_20066.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20066) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20066_00 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD0RA_1LF0LE_1LE0LC_1LB---_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20066_01 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD0RA_1LF0LE_1LG0LC_1LB---_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20066_02 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD0RA_1LF0LE_1RA0LC_1LB---_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20066_03 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD0RA_1RF0LE_1LD0LC_1LG0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20066_04 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD0RB_0LA1LE_0LG1LF_0RB---_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LG_1RD0LB_0RA1RE_0RG1RF_0LB---_0RC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20066_05 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD1LF_1RB1LE_0LC0LD_0LG0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LG_1RD1RF_1LB1RE_0RC0RD_0RG0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20066_06 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD1LF_1RB1LE_0LC0LD_1LG0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LG_1RD1RF_1LB1RE_0RC0RD_1RG0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20066_07 : ~halts (TM_from_str "1RB1RB_1RC0RG_1RD0LD_0LE0RB_1LF1RE_1RA0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_20066_08 : ~halts (TM_from_str "1RB1RB_1RC0RG_1RD1RF_1LE0LD_0LA1LD_0LG0RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20066_09 : ~halts (TM_from_str "1RB1RB_1RC1LB_1LD0RB_0LA0LE_1LF1LD_---0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RB_1RD0LB_0RA0RE_1RF1RD_---0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20066_10 : ~halts (TM_from_str "1RB1RB_1RC1LB_1LD0RB_1LE0LD_0LA0LF_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RB_1RD0LB_1RE0RD_0RA0RF_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20066_11 : ~halts (TM_from_str "1RB1RB_1RC1LD_0LD0RG_1LE1RE_1RF0LB_1LE0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E B [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20066_12 : ~halts (TM_from_str "1RB1RB_1RC1LE_0RD0LE_1LE1RB_0LB0RF_0RG0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20066_13 : ~halts (TM_from_str "1RB1RB_1RC1LE_1LD0RA_1LA0LD_---0LF_0LG0LB_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RE_1RD0LA_1RA0RD_---0RF_0RG0RB_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20066_14 : ~halts (TM_from_str "1RB1RB_1RC1LE_1LD0RA_1LA0LD_---0LF_1LG0LB_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RE_1RD0LA_1RA0RD_---0RF_1RG0RB_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
