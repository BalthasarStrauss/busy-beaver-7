(* SBC7_13341.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13341) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13341_00 : ~halts (TM_from_str "1RB0LB_1RC0LB_0LD0RE_1RE1LB_1RF---_1LA0RG_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13341_01 : ~halts (TM_from_str "1RB0LB_1RC0LB_0LD0RE_1RE1LB_1RF---_1LA0RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13341_02 : ~halts (TM_from_str "1RB0LB_1RC0LB_1LD0LE_0RG0LA_1RC0RF_1RD---_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13341_03 : ~halts (TM_from_str "1RB0LB_1RC0LB_1LD0LE_1RG0LA_---0RF_1RD0RG_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13341_04 : ~halts (TM_from_str "1RB0LB_1RC0LB_1LD1LE_0RG0LA_1RC0RF_---1RD_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13341_05 : ~halts (TM_from_str "1RB0LB_1RC0LB_1LD1LE_1RG0LA_---0RF_0RG1RD_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13341_06 : ~halts (TM_from_str "1RB0LB_1RC0LC_0LD1LF_1RF1LE_1LG0RC_0RE---_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RC_0RD1RF_1LF1RE_1RG0LC_0LE---_0RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13341_07 : ~halts (TM_from_str "1RB0LB_1RC0LC_0RD---_1LE1RF_0LF1RA_0RG1LE_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13341_08 : ~halts (TM_from_str "1RB0LB_1RC0LC_0RD0LC_1LE1RF_0LB0RC_0RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_13341_09 : ~halts (TM_from_str "1RB0LB_1RC0LC_0RD0LG_1RE---_1RF0LF_1LB0RC_1LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13341_10 : ~halts (TM_from_str "1RB0LB_1RC0LC_0RD1RE_1LE1RF_0LB0RC_0RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13341_11 : ~halts (TM_from_str "1RB0LB_1RC0LC_1RD0LE_1LA0LF_1RD0RF_0RG0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13341_12 : ~halts (TM_from_str "1RB0LB_1RC0LC_1RD0LE_1LA0LF_1RD0RG_---0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13341_13 : ~halts (TM_from_str "1RB0LB_1RC0LC_1RD0LE_1LA0LF_1RD0RG_1RB0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13341_14 : ~halts (TM_from_str "1RB0LB_1RC0LD_0LB0RG_0RE1RD_1LF0RG_0LA---_1RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.
