(* SBC7_13206.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13206) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13206_00 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1RE_1LE1RF_0LB0RG_0RE1RG_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_13206_01 : ~halts (TM_from_str "1RB---_1RC0LC_1LD1RD_0RG1LE_0LD1LF_0LG1LA_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_1RD1LD_0LG1RE_0RD1RF_0RG1RA_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D G [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13206_02 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RG_0LE0RE_1LB1RF_1LB1RA_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13206_03 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RG_1LD0LB_1LF0RF_1LB1LA_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LG_1RD0RB_1RF0LF_1RB1RA_0RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13206_04 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RA_1LE1RG_0LB0RC_0RD1RE_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13206_05 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RF_1RE1RG_1LB0LG_1LE0RB_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LF_1LE1LG_1RB0RG_1RE0LB_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13206_06 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RE_0RE1RE_1LF1RA_0LC0RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13206_07 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LG_---0LE_1RB1LF_0LB1LA_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RG_---0RE_1LB1RF_0RB1RA_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13206_08 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RA_0RB0LE_1RB0LF_1LE1LD_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LA_0LB0RE_1LB0RF_1RE1RD_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13206_09 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RF_1LB0LE_0LD0RB_0RG1LA_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LF_1RB0RE_0RD0LB_0LG1RA_1RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13206_10 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RE_1LB0LD_0LF0RA_0LD0RA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD1LE_1RB0RD_0RF0LA_0RD0LA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000100 d1=010100 d1a=01 *)
Lemma sbc7_13206_11 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1LG_1LE1LG_0LE0LF_1LC0LE_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD1RG_1RE1RG_0RE0RF_1RC0RE_1LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [0;0;0;1;0;0] [0;1;0;1;0;0] [1;0;1;0;1;0] [0;1] [0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_13206_12 : ~halts (TM_from_str "1RB---_1RC0RB_0LD0RG_0RG0RE_1LF1LG_0LE0RG_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G G B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13206_13 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_1RF0LE_1LC0RD_1LD0RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RG_1LF0RE_1RC0LD_1RD0LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13206_14 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RB_1LA0LE_1LF1RF_0LC0LG_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0LB_1RA0RE_1RF1LF_0RC0RG_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
