(* SBC7_14613.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14613) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14613_00 : ~halts (TM_from_str "1RB0RC_0LB1LC_0RD---_1LG1RE_1RF0LF_0RD1LG_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14613_01 : ~halts (TM_from_str "1RB0RC_0LB1RC_0RD---_1LE1RF_0LF0RA_1RG0LG_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14613_02 : ~halts (TM_from_str "1RB0RC_0LC---_0LD0LB_1RE1LG_0RF1LE_0RG0RA_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_0RD0RB_1LE1RG_0LF1RE_0LG0LA_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14613_03 : ~halts (TM_from_str "1RB0RC_0LC---_0LD1RD_1LE0RA_1LG1LF_0LC0RC_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_0RD1LD_1RE0LA_1RG1RF_0RC0LC_1LC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14613_04 : ~halts (TM_from_str "1RB0RC_0LC---_0LE0LD_1LC1LA_1LF0RG_0RE1LD_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_0RE0RD_1RC1RA_1RF0LG_0LE1RD_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14613_05 : ~halts (TM_from_str "1RB0RC_0LC---_0LF0RD_0RE1LA_1LC1RF_1RD0LG_0LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14613_06 : ~halts (TM_from_str "1RB0RC_0LC---_0LF0RD_0RE1LA_1LC1RF_1RD0LG_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D F [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14613_07 : ~halts (TM_from_str "1RB0RC_0LC---_0RF1LD_0LE0RF_1RF1RB_0RG0LA_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14613_08 : ~halts (TM_from_str "1RB0RC_0LC---_0RF1RD_0LE0RA_1RG0LC_1LD1RE_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14613_09 : ~halts (TM_from_str "1RB0RC_0LC---_0RF1RD_1LE1LB_1RF0LD_0LA0RG_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14613_10 : ~halts (TM_from_str "1RB0RC_0LC---_0RF1RD_1LE1LD_1RF0LD_1LE0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14613_11 : ~halts (TM_from_str "1RB0RC_0LC---_1LF1RD_1RE0LG_1LF0RG_0LD1RA_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14613_12 : ~halts (TM_from_str "1RB0RC_0LC---_1RA0LD_0RE1LG_1LD1RF_0RG0LD_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14613_13 : ~halts (TM_from_str "1RB0RC_0LC---_1RA0LD_0RE1LG_1RF0LD_0RG0LD_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14613_14 : ~halts (TM_from_str "1RB0RC_0LC---_1RA0LD_0RE1LG_1RF1RF_0RG0LD_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
