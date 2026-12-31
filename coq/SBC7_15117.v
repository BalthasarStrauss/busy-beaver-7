(* SBC7_15117.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15117) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15117_00 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RE_0LE1LG_0RF1LD_0LA0RB_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15117_01 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RE_0LE1RG_0RF1RF_0LA0RB_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15117_02 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RG_0LE0LB_1RF1LC_0LC0RA_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1RD1LG_0RE0RB_1LF1RC_0RC0LA_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0101 d1=1001 d1a=- *)
Lemma sbc7_15117_03 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RG_0LE1RA_0RB1LF_0LA0LC_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F G [1] [0] [0;1] [0] [0;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0101 d1=1001 d1a=- *)
Lemma sbc7_15117_04 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RG_0LE1RA_0RB1LF_0LA0LC_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F G [1] [0] [0;1] [0] [0;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0101 d1=1001 d1a=- *)
Lemma sbc7_15117_05 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RG_0LE1RA_0RB1LF_0LA0LC_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F G [1] [0] [0;1] [0] [0;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15117_06 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LA_1LE0RC_0RD1LF_1LG1LA_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RA_1RE0LC_0LD1RF_1RG1RA_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15117_07 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LD_0RE1LF_1LF1RC_0LC0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15117_08 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LF_1RE1RG_0LF0RA_0LA1RF_1LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_15117_09 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0RA_0LE1RE_0LG1LF_1LE0RC_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1LD0LA_0RE1LE_0RG1RF_1RE0LC_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15117_10 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0RA_1LE0LA_0RD0LF_1LG1LB_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1LD0LA_1RE0RA_0LD0RF_1RG1RB_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=011110 d1=011010 d1a=011 *)
Lemma sbc7_15117_11 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0RA_1LE0RC_1LF1LF_0LG0LF_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1LD0LA_1RE0LC_1RF1RF_0RG0RF_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110011 d1=010011 d1a=- *)
Lemma sbc7_15117_12 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0RA_1LE1LG_0LC1LF_0LG0LC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1LD0LA_1RE1RG_0RC1RF_0RG0RC_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C E [0] [0] [0;0;1] [0] [1;1;0;0;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15117_13 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0RE_1LE0LA_1RB0LF_1LG0RE_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1LD0LE_1RE0RA_1LB0RF_1RG0LE_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15117_14 : ~halts (TM_from_str "1RB0RG_0RC---_1RD1LC_1LE0RC_0RD1LF_1LG1LA_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1LD1RC_1RE0LC_0LD1RF_1RG1RA_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
