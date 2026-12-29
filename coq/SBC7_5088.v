(* SBC7_5088.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5088) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5088_00 : ~halts (TM_from_str "1RB0RC_0LA0LC_0LD0RG_1RE0LE_0RF1RC_1LC1RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5088_01 : ~halts (TM_from_str "1RB0RC_0LA0LC_0LD0RG_1RE1LC_0RF---_1LC1RA_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5088_02 : ~halts (TM_from_str "1RB0RC_0LA0LC_0LD0RG_1RE1RF_0RF---_1LC1RA_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5088_03 : ~halts (TM_from_str "1RB0RC_0LA0LC_0RD1RA_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5088_04 : ~halts (TM_from_str "1RB0RC_0LA0LC_0RD1RA_1RE0LE_0LF1RG_1LD1RF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5088_05 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD0LA_1LE0RG_1LB0LF_0LE---_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RC_1LD0RA_1RE0LG_1RB0RF_0RE---_0LC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5088_06 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD0LA_1LE0RG_1LB0LF_0LE---_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RC_1LD0RA_1RE0LG_1RB0RF_0RE---_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5088_07 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD0LE_1LC0RG_0LF---_1LB1RD_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RC_1LD0RE_1RC0LG_0RF---_1RB1LD_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=011110 d1a=- *)
Lemma sbc7_5088_08 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD0LF_1RE1RG_1LB0RA_0LE1LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5088_09 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD0LF_1RE1RG_1LC0RA_1LC1LA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5088_10 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD0LG_1LE0RG_1LB0LF_0LE---_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RC_1LD0RG_1RE0LG_1RB0RF_0RE---_0LC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5088_11 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD0LG_1LE0RG_1LB0LF_0LE---_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RC_1LD0RG_1RE0LG_1RB0RF_0RE---_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5088_12 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD0RB_1LE0RG_1LB0LF_0LE---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RC_1LD0LB_1RE0LG_1RB0RF_0RE---_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5088_13 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD0RC_1LE0RG_1LB0LF_0LE---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RC_1LD0LC_1RE0LG_1RB0RF_0RE---_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5088_14 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD0RC_1LE1RA_1LF0LE_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RC_1LD0LC_1RE1LA_1RF0RE_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.
