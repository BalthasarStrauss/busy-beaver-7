(* SBC7_18665.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18665) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18665_00 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_0LE0RC_1RF0LA_0RG1LD_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18665_01 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_0LE0RE_1RF0LA_0RG0LF_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18665_02 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_0LE0RE_1RF0LA_0RG1LD_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18665_03 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_1RE0RA_1LA0LC_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0LD1LC_1LE0LA_1RA0RC_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18665_04 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_1RE0RA_1LA0RB_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0LD1LC_1LE0LA_1RA0LB_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18665_05 : ~halts (TM_from_str "1RB0LF_0LC---_0RF0RD_0LE0RA_1RC1LD_1LG1RE_0LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18665_06 : ~halts (TM_from_str "1RB0LF_0LC---_0RF0RD_0LE1RG_1RC1LG_1LD1RE_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18665_07 : ~halts (TM_from_str "1RB0LF_0LC---_1LA1RD_1RE0RG_1RC1LE_1RD1LC_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18665_08 : ~halts (TM_from_str "1RB0LF_0LC---_1RD1LC_1RG0RE_0LF1LB_0RD0LA_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18665_09 : ~halts (TM_from_str "1RB0LF_0LC---_1RF1LD_1LE0RG_0LC1RA_0RD0LB_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_1LF1RD_1RE0LG_0RC1LA_0LD0RB_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18665_10 : ~halts (TM_from_str "1RB0LF_0LC0LC_1LG0RD_1RE---_1LA0RF_0RC0LG_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18665_11 : ~halts (TM_from_str "1RB0LF_0LC0LC_1RE0RD_1RE---_1LA0RF_1RC1LG_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18665_12 : ~halts (TM_from_str "1RB0LF_0LC0LD_0LA1RD_0RE0RG_1LC1RA_0RE1LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18665_13 : ~halts (TM_from_str "1RB0LF_0LC0LE_0RD1RC_1LE1RA_0LA0RG_0RB1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18665_14 : ~halts (TM_from_str "1RB0LF_0LC0LE_0RD1RC_1LE1RA_0LA0RG_0RD1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
