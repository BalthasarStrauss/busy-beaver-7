(* SBC7_13823.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13823) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13823_00 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1RD_0LA---_0RF0RD_1LB1RG_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13823_01 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1RD_0LA---_0RF0RD_1LB1RG_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13823_02 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1RD_0LA---_0RF0RD_1LB1RG_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13823_03 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1RD_0LA---_0RF1LB_1LB1RG_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13823_04 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1RD_0LA---_0RF1LB_1LC1RG_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13823_05 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1RD_0LA---_0RF1LD_1LB1RG_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13823_06 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1RD_0LA---_0RF1LG_1LB1RC_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13823_07 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1RD_0LA---_0RF1RD_1LB1RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13823_08 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1RD_0LA---_0RF1RD_1LB1RG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13823_09 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1RD_0LA---_0RF1RD_1LB1RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13823_10 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1RD_0LA---_0RF1RD_1LB1RG_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13823_11 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RF1RD_1LB1RF_1RG0LB_0LF1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_1LF1LD_1RB1LF_1LG0RB_0RF1RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C E [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13823_12 : ~halts (TM_from_str "1RB0LE_0LC0RF_0LA1RD_1LA0LC_1LD1LG_1RB0RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0RA1LD_1RA0RC_1RD1RG_1LB0LA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13823_13 : ~halts (TM_from_str "1RB0LE_0LC0RF_0LA1RD_1LA0LC_1LD1LG_1RB1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0RA1LD_1RA0RC_1RD1RG_1LB1RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13823_14 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RF1LD_1RA---_0LB1LF_1RG0LB_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0LF1RD_1LA---_0RB1RF_1LG0RB_1RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
