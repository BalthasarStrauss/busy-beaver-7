(* SBC7_18989.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18989) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18989_00 : ~halts (TM_from_str "1RB0RE_0LC0LE_1RF1LD_1LE1LG_0LC1RF_0RD0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RE_1LF1RD_1RE1RG_0RC1LF_0LD0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18989_01 : ~halts (TM_from_str "1RB0RE_0LC0LF_0LD0RB_1RE1LC_0RF1LG_1LC1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18989_02 : ~halts (TM_from_str "1RB0RE_0LC0LF_0LG1LD_1RA0RF_1RD---_0RA1LC_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18989_03 : ~halts (TM_from_str "1RB0RE_0LC0LF_1RE1LD_0LC0RB_0RF1LG_1LB1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18989_04 : ~halts (TM_from_str "1RB0RE_0LC0LF_1RE1LD_0LC0RB_0RF1LG_1LD1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18989_05 : ~halts (TM_from_str "1RB0RE_0LC0LF_1RE1LD_1LB0RB_0RD1LA_0RC0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RF_1LE1RD_1RB0LB_0LD1RA_0LC0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18989_06 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RD1RA_1RF0RD_0RB1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18989_07 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RD1RA_1RF0RF_0RB1RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18989_08 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RD1RA_1RF0RF_0RB1RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18989_09 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RD1RA_1RF0RF_0RB1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18989_10 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RD1RA_1RF0RF_0RB1RA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18989_11 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RD1RA_1RF0RF_0RB1RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18989_12 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RD1RA_1RF0RF_1LG1RA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18989_13 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RE1RA_1RF0RD_0RB1RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18989_14 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RE1RA_1RF0RD_0RB1RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
