(* SBC7_13094.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13094) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13094_00 : ~halts (TM_from_str "1RB---_1LC1RA_0LE0RD_0RF0LB_1RD1RF_1LC1RG_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13094_01 : ~halts (TM_from_str "1RB---_1LC1RA_0LF0RD_0RE0LE_1LC1RG_1RD1LC_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13094_02 : ~halts (TM_from_str "1RB---_1LC1RA_0LF0RD_0RE0LE_1LC1RG_1RD1RB_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13094_03 : ~halts (TM_from_str "1RB---_1LC1RA_0LF0RD_0RE0LE_1LC1RG_1RD1RE_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13094_04 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LE0RB_1RA1LF_0LG0LA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RE0LB_1LA1RF_0RG0RA_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13094_05 : ~halts (TM_from_str "1RB---_1LC1RB_0RB0LD_1RE1RC_1LF0LF_1LA1LG_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LB0RD_1LE1LC_1RF0RF_1RA1RG_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13094_06 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LB_1RA1RE_1LD1RF_0RC0RG_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_13094_07 : ~halts (TM_from_str "1RB---_1LC1RC_0RE1LD_1LE0RF_1RF0LG_0RA0RG_0LE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13094_08 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1RD_1RF1LC_1RE1RC_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100 d1=101 d1a=- *)
Lemma sbc7_13094_09 : ~halts (TM_from_str "1RB---_1LC1RC_1RE1LD_1LE0RF_1RF0LG_0RA0RE_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G C B [0] [1] [1] [1] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13094_10 : ~halts (TM_from_str "1RB---_1LC1RD_0LD1LA_0RF0LE_0RB1RC_0LG0RE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13094_11 : ~halts (TM_from_str "1RB---_1LC1RD_0RB1LD_0LE0LF_0LF0RF_1RG0LG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0LB1RD_0RE0RF_0RF0LF_1LG0RG_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [0] [1;0] [0] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13094_12 : ~halts (TM_from_str "1RB---_1LC1RE_0RA0LD_1RA0LG_1LB1RF_0RD0RG_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13094_13 : ~halts (TM_from_str "1RB---_1LC1RE_0RD0LC_0LB1LA_1LF1RA_0LE0RG_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13094_14 : ~halts (TM_from_str "1RB---_1LC1RE_0RE0LD_1LB1RG_0RF0LE_1RB0RA_0RG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
