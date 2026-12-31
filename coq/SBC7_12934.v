(* SBC7_12934.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12934) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_12934_00 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RG_0RF---_1RA1RG_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12934_01 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA1RB_1RF---_1LF0RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_12934_02 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA1RE_0RF---_1RG1LF_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12934_03 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA1RF_0RF---_0RG0RF_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12934_04 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA1RF_1LD---_0RG0RF_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12934_05 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RF_1LE---_0RF1RF_0RG0LA_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12934_06 : ~halts (TM_from_str "1RB0LB_0RC0LD_1RD1RE_1LC1LG_0RF1LF_1RA0RB_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12934_07 : ~halts (TM_from_str "1RB0LB_0RC0LD_1RD1RF_0LD1LE_0LA---_1LC0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12934_08 : ~halts (TM_from_str "1RB0LB_0RC0LE_1LB0RD_1RC1LG_1LF1RD_1RC0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RE_1RB0LD_1LC1RG_1RF1LD_1LC0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12934_09 : ~halts (TM_from_str "1RB0LB_0RC0LE_1LD1LE_0RB0LA_1RC0RF_0RG1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12934_10 : ~halts (TM_from_str "1RB0LB_0RC0LE_1LD1RA_0LA0RC_1LG0RF_0RE---_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12934_11 : ~halts (TM_from_str "1RB0LB_0RC0LE_1LD1RE_0LA0LD_0RF1RF_1RC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12934_12 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD0RB_1LB0RF_0LA0LA_1RG---_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12934_13 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD0RC_1LB0RF_0LA0LE_1RG---_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12934_14 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD0RC_1LB0RF_0LA1RB_1RG---_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
