(* SBC7_13345.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13345) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13345_00 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD0LE_1RB0LA_1RD0RE_1RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13345_01 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD0RD_1RE0LA_1RA0RB_0LG0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13345_02 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD0RG_0LA1RE_---0LB_0RC1RF_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13345_03 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD0RG_0LA1RE_---0LB_0RC1RF_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=101 *)
Lemma sbc7_13345_04 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1LC_1RG0LE_1LC1LA_---0RD_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RF_1RD1RC_1LG0RE_1RC1RA_---0LD_0RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_13345_05 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1LC_1RG0LE_1LC1LA_---0RD_1LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RF_1RD1RC_1LG0RE_1RC1RA_---0LD_1RG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13345_06 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RE_0LA1RC_1LF0RG_0RC1RF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13345_07 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RE_0LA1RC_1LF0RG_0RC1RF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13345_08 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RE_0LA1RC_1LF1RG_0RC1RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13345_09 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RE_0LA1RC_1LF1RG_0RC1RF_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13345_10 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RE_0LA1RC_1LF1RG_0RC1RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_13345_11 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RE_0LA1RC_1RF0RG_0RC0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_13345_12 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RE_0LA1RC_1RF0RG_0RC1RF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13345_13 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RE_0LA1RC_1RF0RG_0RC1RF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_13345_14 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RE_0LA1RC_1RF0RG_0RC1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.
