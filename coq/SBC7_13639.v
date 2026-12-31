(* SBC7_13639.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13639) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13639_00 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE1RF_0RF1LC_1LE0LA_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE1LF_0LF1RC_1RE0RA_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13639_01 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1LE_0LE0LG_1RE1LF_0LA0RF_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1RE_0RE0RG_1LE1RF_0RA0LF_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13639_02 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1LE_0LE1RC_0RG1LF_0LA1RB_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1RE_0RE1LC_0LG1RF_0RA1LB_1LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13639_03 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1LE_0LE1RG_0RF1LC_0LA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1RE_0RE1LG_0LF1RC_0RA0LF_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13639_04 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1LF_0LE1RF_1RB1LC_0RG0LA_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1RF_0RE1LF_1LB1RC_0LG0RA_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_13639_05 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RA_0LE0RF_0RG0LF_1RE1LC_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1LA_0RE0LF_0LG0RF_1LE1RC_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [1] [1] [0;1;1] [1] [1;1;1;0;0;1] [1;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13639_06 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RD_1RE0LG_0RF1LF_0LA0RE_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13639_07 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RE_0LE1LD_0RG1LF_0LE1RA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13639_08 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RE_0LE1RD_0RG1LF_0LE1RA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13639_09 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RE_0LE1RF_0RG1LF_0LE1RA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13639_10 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RE_0RE1LF_0RG1LF_0LE1RA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13639_11 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RF_0RD1LE_0LF1RA_0RG1LE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13639_12 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RF_1LE0RA_0LA1LE_1RE0RG_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1LF_1RE0LA_0RA1RE_1LE0LG_0RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E A [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13639_13 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RG_0LE1LB_1LG1LF_0LA0RF_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1LG_0RE1RB_1RG1RF_0RA0LF_0RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13639_14 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RG_0RE0LB_0LB1LF_0LA0RB_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
