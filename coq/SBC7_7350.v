(* SBC7_7350.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7350) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_7350_00 : ~halts (TM_from_str "1RB1LB_1RC0RG_1RD---_1LE1RA_1RD0LF_1LD0LE_1RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LG_1LD---_1RE1LA_1LD0RF_1RD0RE_1LC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_7350_01 : ~halts (TM_from_str "1RB1LB_1RC0RG_1RD---_1LE1RA_1RD0LF_1LD0LE_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LG_1LD---_1RE1LA_1LD0RF_1RD0RE_1LC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_7350_02 : ~halts (TM_from_str "1RB1LB_1RC0RG_1RD---_1LE1RA_1RD0LF_1LD0LE_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LG_1LD---_1RE1LA_1LD0RF_1RD0RE_1LE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_7350_03 : ~halts (TM_from_str "1RB1LB_1RC0RG_1RD---_1LE1RA_1RD0LF_1LD0LE_1RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LG_1LD---_1RE1LA_1LD0RF_1RD0RE_1LE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7350_04 : ~halts (TM_from_str "1RB1LB_1RC0RG_1RD0LA_1LE1RD_1RF0LD_---0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7350_05 : ~halts (TM_from_str "1RB1LB_1RC0RG_1RD0LD_0RE1RF_1LF1RA_0LC---_1LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7350_06 : ~halts (TM_from_str "1RB1LB_1RC0RG_1RD0LD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7350_07 : ~halts (TM_from_str "1RB1LB_1RC0RG_1RD0LF_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7350_08 : ~halts (TM_from_str "1RB1LB_1RC0RG_1RD1RD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7350_09 : ~halts (TM_from_str "1RB1LB_1RC1LA_0RD0LF_0RE---_1LF0RG_0LG0LC_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RA_0LD0RF_0LE---_1RF0LG_0RG0RC_0RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=001010 d1a=- *)
Lemma sbc7_7350_10 : ~halts (TM_from_str "1RB1LB_1RC1LC_0LD0LA_0LA0RE_1RF---_0RG1RD_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RC_0RD0RA_0RA0LE_1LF---_0LG1LD_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;0;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=001010 d1a=- *)
Lemma sbc7_7350_11 : ~halts (TM_from_str "1RB1LB_1RC1LC_0LD0LA_0LA0RE_1RF---_0RG1RD_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RC_0RD0RA_0RA0LE_1LF---_0LG1LD_1RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;0;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7350_12 : ~halts (TM_from_str "1RB1LB_1RC1LC_0RD0RB_1LE1RB_0LF0LE_0LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RC_0LD0LB_1RE1LB_0RF0RE_0RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7350_13 : ~halts (TM_from_str "1RB1LB_1RC1LC_0RD0RD_1LE1RB_0LF0LE_0LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RC_0LD0LD_1RE1LB_0RF0RE_0RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7350_14 : ~halts (TM_from_str "1RB1LB_1RC1LC_0RD0RD_1LE1RB_0LF1LG_0LA0LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RC_0LD0LD_1RE1LB_0RF1RG_0RA0RE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
