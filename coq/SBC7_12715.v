(* SBC7_12715.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12715) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_12715_00 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RE_0LE0LA_0RA0LF_1LG1LD_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LE_0RE0RA_0LA0RF_1RG1RD_0LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12715_01 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB---_0LF0LA_0LB0RE_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB---_0RF0RA_0RB0LE_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12715_02 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB0LB_0LF0LA_0LB0RE_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB0RB_0RF0RA_0RB0LE_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12715_03 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB0LB_0LF0LA_0LD1RF_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB0RB_0RF0RA_0RD1LF_0LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12715_04 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB0LB_0LF0LA_1RC0RE_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB0RB_0RF0RA_1LC0LE_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12715_05 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB0LB_0LF0LA_1RE1RC_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB0RB_0RF0RA_1LE1LC_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12715_06 : ~halts (TM_from_str "1RB---_0RC1LE_0RD0LA_1LA0RC_0LG0LF_1RG0LB_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0LD0RA_1RA0LC_0RG0RF_1LG0RB_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12715_07 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1LA_0RB0RG_0LF0RE_1RB1LC_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1RA_0LB0LG_0RF0LE_1LB1RC_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12715_08 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_1LB---_0LF0LA_0RG0LB_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LF_1RB---_0RF0RA_0LG0RB_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B E [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_12715_09 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_1LB0LB_0LF0LA_0RA1RG_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LF_1RB0RB_0RF0RA_0LA1LG_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12715_10 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_1LB0RA_0LF0LA_1RG0LB_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LF_1RB0LA_0RF0RA_1LG0RB_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12715_11 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_1LB1LG_0LF0RD_0RG0LB_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LF_1RB1RG_0RF0LD_0LG0RB_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B E [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=011001 d1a=011 *)
Lemma sbc7_12715_12 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RG_0RB0RD_0LF1LD_0LG0RD_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G D [0] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12715_13 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RG_0RE0RD_1LF1RA_0LG0RD_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G B E [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12715_14 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RG_1LE1RA_0RC1LF_0LG0LC_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0RD1LG_1RE1LA_0LC1RF_0RG0RC_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
