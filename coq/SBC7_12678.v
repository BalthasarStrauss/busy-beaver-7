(* SBC7_12678.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12678) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12678_00 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1LA_0LE1LD_1RA0LC_0RG0RF_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD1RA_0RE1RD_1LA0RC_0LG0LF_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12678_01 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RG_0RE0LD_1LF1RA_0LC1RG_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12678_02 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1LG_1LE0RE_0LF1LA_1RC1LD_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_0LD1RG_1RE0LE_0RF1RA_1LC1RD_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12678_03 : ~halts (TM_from_str "1RB---_1RC0LG_1LC0LD_1LF1LE_0LB1RG_1LA1LF_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RC0RD_1RF1RE_0RB1LG_1RA1RF_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12678_04 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LG_---0LE_1RB1LF_0LB1LA_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RG_---0RE_1LB1RF_0RB1RA_0RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12678_05 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1LG_1LA0LE_1RB1LF_0LB1LD_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD1RG_1RA0RE_1LB1RF_0RB1RD_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=- *)
Lemma sbc7_12678_06 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF1RB_0LG0LD_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_12678_07 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF1RF_1RC0LD_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_12678_08 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LE_0LE0LE_1RA1LF_0RG1RF_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [1] [0] [0;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_12678_09 : ~halts (TM_from_str "1RB---_1RC0RB_0RD1LB_1LE1RG_0LF1RE_0LA0LG_0RF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C F [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12678_10 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_1RB0LE_1LC0RA_0LG0LA_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RF_1LB0RE_1RC0LA_0RG0RA_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12678_11 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_1RB1LE_0LC0RD_0RG0RA_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=11 *)
Lemma sbc7_12678_12 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_0LF1LE_1RD0LC_1RD1RA_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_12678_13 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0LF_1LE0RF_0LG0RF_0RA1LE_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E B F [1] [0] [0;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12678_14 : ~halts (TM_from_str "1RB---_1RC0RC_0RD1LE_1LE0RA_0RF1LC_1RD0LG_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
