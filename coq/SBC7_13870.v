(* SBC7_13870.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13870) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13870_00 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA0RC_1LF1LG_0RE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA0LC_1RF1RG_0LE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D G E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13870_01 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA0RG_1LF0RA_0LA0LF_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA0LG_1RF0LA_0RA0RF_0RG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13870_02 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA0RG_1LF1LB_0LA0LF_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA0LG_1RF1RB_0RA0RF_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13870_03 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA0RG_1LF1LB_0LA0LF_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA0LG_1RF1RB_0RA0RF_0RG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13870_04 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA0RG_1LF1LB_0LA0LF_1LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA0LG_1RF1RB_0RA0RF_1RG1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13870_05 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA1LE_1LF0RG_0LA0LF_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA1RE_1RF0LG_0RA0RF_1LB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13870_06 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA1LG_1LF1LB_0LA0LF_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA1RG_1RF1RB_0RA0RF_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13870_07 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA1LG_1LF1LB_0LA0RD_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA1RG_1RF1RB_0RA0LD_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13870_08 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LE1LF_1RB0LF_1LG1LB_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RE1RF_1LB0RF_1RG1RB_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13870_09 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_1LA0LG_1RF0LF_1RD0LC_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=10100 d1=11100 d1a=- *)
Lemma sbc7_13870_10 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RE_0LA0LC_1LF1RG_1LD0LF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LE_0RA0RC_1RF1LG_1RD0RF_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [1;0;1;0;0] [1;1;1;0;0] [1;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13870_11 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RE_1LA0RC_1LF0LA_1RA1LG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LE_1RA0LC_1RF0RA_1LA1RG_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13870_12 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RE_1LA1LC_1LF0LA_1RA1LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LE_1RA1RC_1RF0RA_1LA1RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011110 d1a=- *)
Lemma sbc7_13870_13 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RF_0LA1LG_1LF0RA_0LD1RG_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LF_0RA1RG_1RF0LA_0RD1LG_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13870_14 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RF_1LA0RC_1LF1LB_0RG0LG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LF_1RA0LC_1RF1RB_0LG0RG_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
