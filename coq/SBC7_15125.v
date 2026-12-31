(* SBC7_15125.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15125) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_15125_00 : ~halts (TM_from_str "1RB0RG_0RC0LF_0LC1LD_0LE1LB_1RA0LF_1RC0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RF_0RC1RD_0RE1RB_1LA0RF_1LC0LE_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [0] [1;0] [0] [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_15125_01 : ~halts (TM_from_str "1RB0RG_0RC0LF_0LC1LD_0LE1LD_1RA0LF_1LD0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RF_0RC1RD_0RE1RD_1LA0RF_1RD0LE_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [0] [1;0] [0] [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15125_02 : ~halts (TM_from_str "1RB0RG_0RC0LF_0LD0LA_0RE0RF_1RF0LG_1LE0RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15125_03 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD---_1LE0RF_1LA0LB_1LA0LA_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RF_0LD---_1RE0LF_1RA0RB_1RA0RA_1RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15125_04 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD---_1LE1RG_1LA1RC_0RD1LF_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15125_05 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD0RB_1LE1RA_0LF1RB_0LA1RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15125_06 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD0RB_1LE1RA_1LA0RG_---0LA_0LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15125_07 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD0RB_1LE1RA_1LA1RE_---0LA_0LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15125_08 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD0RB_1LE1RA_1LA1RF_---0LA_0LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15125_09 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD0RB_1LE1RA_1LA1RF_---0LA_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15125_10 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD0RB_1LE1RA_1LA1RF_---0LA_0LD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15125_11 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD0RB_1LE1RA_1LA1RF_---0LA_0LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15125_12 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD0RB_1LE1RA_1LA1RF_---0LA_0LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110010 d1=110001 d1a=- *)
Lemma sbc7_15125_13 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD1RC_1RE0LE_1LB0LA_0LE1LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C E [0] [0] [1;0;0] [0] [1;1;0;0;1;0] [1;1;0;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15125_14 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD---_0LE0LA_1RE1RA_0LE1LF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
