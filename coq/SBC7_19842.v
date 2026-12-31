(* SBC7_19842.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19842) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19842_00 : ~halts (TM_from_str "1RB1LF_0LC---_0LA1RD_0RE0LG_1LD0RF_1LG0RC_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0RA1LD_0LE0RG_1RD0LF_1RG0LC_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19842_01 : ~halts (TM_from_str "1RB1LF_0LC---_0LA1RD_1RE0RB_0RF0LE_1LG0RC_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0RA1LD_1LE0LB_0LF0RE_1RG0LC_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19842_02 : ~halts (TM_from_str "1RB1LF_0LC---_0LA1RD_1RE0RB_0RF0RC_1LG0RC_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0RA1LD_1LE0LB_0LF0LC_1RG0LC_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D G [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19842_03 : ~halts (TM_from_str "1RB1LF_0LC---_0LE1RD_0RE0RB_1LF1RG_0LA0RD_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19842_04 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_1LE0RC_1LA0LA_1LG0LE_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0LD1LC_1RE0LC_1RA0RA_1RG0RE_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19842_05 : ~halts (TM_from_str "1RB1LF_0LC---_1LB0LD_1RE0LA_0RF0RC_0RG0RE_0LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19842_06 : ~halts (TM_from_str "1RB1LF_0LC---_1LD1RC_1LA1RE_0LA0RC_0LA0LG_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RD1LC_1RA1LE_0RA0LC_0RA0RG_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19842_07 : ~halts (TM_from_str "1RB1LF_0LC---_1LD1RC_1LA1RE_0LA0RC_0LA0LG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RD1LC_1RA1LE_0RA0LC_0RA0RG_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19842_08 : ~halts (TM_from_str "1RB1LF_0LC---_1LD1RC_1LA1RE_0RD0RC_0LA0LG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RD1LC_1RA1LE_0LD0LC_0RA0RG_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19842_09 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0LG_0LD0RC_0RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0RG_0RD0LC_0LG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19842_10 : ~halts (TM_from_str "1RB1LF_0LC---_1RE1LD_0LE1RA_0RF0LB_1LB0RG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1LE1RD_0RE1LA_0LF0RB_1RB0LG_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_19842_11 : ~halts (TM_from_str "1RB1LF_0LC---_1RE1LD_1LE0RE_1RA1RG_1LB1RC_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19842_12 : ~halts (TM_from_str "1RB1LF_0LC---_1RE1RD_1RC0RF_1LC0RA_0LG0LG_1LE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C E [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_19842_13 : ~halts (TM_from_str "1RB1LF_0LC---_1RG0LD_1RE0LG_1LA1RC_0LC0RF_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19842_14 : ~halts (TM_from_str "1RB1LF_0LC0LB_0LA1RD_0RE---_0RF1LA_1LB0RG_0RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RB_0RA1LD_0LE---_0LF1RA_1RB0LG_0LB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
