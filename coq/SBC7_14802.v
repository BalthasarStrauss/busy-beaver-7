(* SBC7_14802.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14802) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14802_00 : ~halts (TM_from_str "1RB0RE_0LC---_0LG1RD_1LE1RF_0RG0LF_1RG0RB_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14802_01 : ~halts (TM_from_str "1RB0RE_0LC---_0RA1LD_0LE1RA_1RF0LC_0RG0RD_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14802_02 : ~halts (TM_from_str "1RB0RE_0LC---_0RA1LD_1RA0LG_1RF0LG_1RA0RC_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14802_03 : ~halts (TM_from_str "1RB0RE_0LC---_0RA1LD_1RA1RG_1RF0LA_1RA0RC_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14802_04 : ~halts (TM_from_str "1RB0RE_0LC---_0RD0LC_1LE1RG_0LF0RC_1RC1RB_1LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14802_05 : ~halts (TM_from_str "1RB0RE_0LC---_0RF0LD_0RE1LF_1RA1LG_1LE0RD_0RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14802_06 : ~halts (TM_from_str "1RB0RE_0LC---_0RF0LD_0RE1RB_1LB1RC_1LG0RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14802_07 : ~halts (TM_from_str "1RB0RE_0LC---_0RF0RD_0LE1RA_1RC0LG_1LD1RE_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14802_08 : ~halts (TM_from_str "1RB0RE_0LC---_0RF0RD_0LE1RA_1RC0LG_1LD1RE_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14802_09 : ~halts (TM_from_str "1RB0RE_0LC---_0RG1LD_0LE1RA_1RF0LC_0RG0RD_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_14802_10 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LA_1RG0RF_0LG0LB_0RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD1RC_1LA0RA_1LG0LF_0RG0RB_0LD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [1;1;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14802_11 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA1RF_0RD1RF_1LG0RG_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14802_12 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA1RF_0RE1RF_1LG0RG_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14802_13 : ~halts (TM_from_str "1RB0RE_0LC---_1LE0LD_1LC0RF_1RD0LG_0RA1LF_1LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RE0RD_1RC0LF_1LD0RG_0LA1RF_1RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14802_14 : ~halts (TM_from_str "1RB0RE_0LC---_1LE1LD_0RA0LG_0LF1RD_1RG1LC_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RE1RD_0LA0RG_0RF1LD_1LG1RC_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
