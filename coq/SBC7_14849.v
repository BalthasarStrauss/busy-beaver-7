(* SBC7_14849.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14849) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14849_00 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD1RA_0LA1RF_0LC0RF_0RG0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14849_01 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD1RA_0LA1RF_0LF0RG_1LD0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14849_02 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD1RA_0LA1RG_0LC0RF_0RB---_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14849_03 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD1RA_0LA1RG_0LC0RF_0RG---_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14849_04 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD1RB_0LA---_0LF0RA_1LG0RE_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD1LB_0RA---_0RF0LA_1RG0LE_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14849_05 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD1RB_0LA---_0LF0RA_1LG1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD1LB_0RA---_0RF0LA_1RG1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14849_06 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD1RB_0LA---_0LF0RA_1LG1RD_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD1LB_0RA---_0RF0LA_1RG1LD_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14849_07 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD1RF_0LA0LG_0LC0LB_0RG---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14849_08 : ~halts (TM_from_str "1RB0RE_0RC0LE_1RD0LF_1LB0RG_0RD0LE_1LC1RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14849_09 : ~halts (TM_from_str "1RB0RE_0RC0LE_1RD1LA_0LA0RE_1LF0RB_0LG---_1LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C E [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14849_10 : ~halts (TM_from_str "1RB0RE_0RC0LE_1RD1RA_1LB0RD_1LF0RG_1RD1RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14849_11 : ~halts (TM_from_str "1RB0RE_0RC0LF_0LD---_1LA1RA_1RA0RD_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14849_12 : ~halts (TM_from_str "1RB0RE_0RC0LF_0RD1LA_1LE1RF_0LF0RC_1RC0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14849_13 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LC0LD_1RD1RA_1RA1RG_0LD1LF_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14849_14 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD0LA_0RE0LB_1LC1RF_1LG0RB_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
