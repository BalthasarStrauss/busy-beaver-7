(* SBC7_16471.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16471) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16471_00 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0RA_1RE1RA_1LD0RB_1LD0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16471_01 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD1LE_0LC---_0RB0LF_1RG1LA_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [1] [0] [1;0] [0] [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16471_02 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD---_1LE0RE_0LB0RG_0LB0LF_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD---_1RE0LE_0RB0LG_0RB0RF_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16471_03 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD---_1LE0RE_0LB0RG_0LB0LF_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD---_1RE0LE_0RB0LG_0RB0RF_0LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16471_04 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD---_1LE0RE_0LB0RG_0LB0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD---_1RE0LE_0RB0LG_0RB0RF_0LA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16471_05 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD---_1LE0RE_0LB0RG_0LB0LF_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD---_1RE0LE_0RB0LG_0RB0RF_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16471_06 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD---_1LE0RE_0LB1LC_1LD1RG_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD---_1RE0LE_0RB1RC_1RD1LG_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16471_07 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD---_1LE0RG_0RA0LC_0LB0LF_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD---_1RE0LG_0LA0RC_0RB0RF_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16471_08 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD---_1LE0RG_0RA1LF_0LB0LF_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD---_1RE0LG_0LA1RF_0RB0RF_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16471_09 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD---_1LE0RG_0RA1LG_0LB0LF_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD---_1RE0LG_0LA1RG_0RB0RF_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_16471_10 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD---_1LE1RE_0LB0RE_1LG0LE_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD---_1RE1LE_0RB0LE_1RG0RE_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16471_11 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD0LD_1LE0RG_0LB0RE_0LC---_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD0RD_1RE0LG_0RB0LE_0RC---_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16471_12 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD0LF_1LE0RG_0LB0RE_0LC---_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD0RF_1RE0LG_0RB0LE_0RC---_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16471_13 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD0LF_1LE0RG_0LB0RE_0LC---_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD0RF_1RE0LG_0RB0LE_0RC---_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16471_14 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD0LF_1LE0RG_0LB1RC_0LC---_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD0RF_1RE0LG_0RB1LC_0RC---_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
