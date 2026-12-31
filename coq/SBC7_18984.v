(* SBC7_18984.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18984) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18984_00 : ~halts (TM_from_str "1RB0RE_0LC---_0LE1RD_1RE0RB_0RF1LG_1LG1RD_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18984_01 : ~halts (TM_from_str "1RB0RE_0LC---_0RD0LC_1LE1RF_0LF0RG_1RG0LC_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18984_02 : ~halts (TM_from_str "1RB0RE_0LC---_0RF0LD_0RE1LB_1LB1RC_1LG1RF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_18984_03 : ~halts (TM_from_str "1RB0RE_0LC---_1LD0LB_1RA1LF_0RF1RD_1LB0RG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD0RB_1LA1RF_0LF1LD_1RB0LG_1RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D C [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18984_04 : ~halts (TM_from_str "1RB0RE_0LC---_1LD0LC_1RA0LC_1RF1LF_0RD0RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18984_05 : ~halts (TM_from_str "1RB0RE_0LC---_1LD0LC_1RA0LC_1RF1LG_0RD0RG_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_18984_06 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LA_1RG0RF_1RA0LB_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD1RC_1LA0RA_1LG0LF_1LA0RB_0LF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [1;1;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18984_07 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1RC_0LG0RA_0RF0RB_1LD1RG_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_18984_08 : ~halts (TM_from_str "1RB0RE_0LC---_1LE0LD_1LC0RF_1RD0LG_0RA0RE_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RE0RD_1RC0LF_1LD0RG_0LA0LE_1RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18984_09 : ~halts (TM_from_str "1RB0RE_0LC---_1LF1LD_1RE0LE_0RG0RB_0LD0RA_1LF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18984_10 : ~halts (TM_from_str "1RB0RE_0LC---_1LF1RD_1RE0LE_0RC0RB_0LG0RA_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18984_11 : ~halts (TM_from_str "1RB0RE_0LC---_1LF1RD_1RE0LE_0RC0RG_0LD0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18984_12 : ~halts (TM_from_str "1RB0RE_0LC---_1LF1RD_1RE0LG_0RC0RB_0LD0RA_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18984_13 : ~halts (TM_from_str "1RB0RE_0LC---_1LF1RD_1RE0LG_0RC0RB_0LD0RA_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18984_14 : ~halts (TM_from_str "1RB0RE_0LC---_1LF1RD_1RE0LG_0RC0RB_0LD0RA_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
