(* SBC7_12743.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12743) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12743_00 : ~halts (TM_from_str "1RB0LA_0LC1LA_0RG1LD_1RE0RB_1LA0RF_1RD1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12743_01 : ~halts (TM_from_str "1RB0LA_0LC1LF_0LD1LC_1RE1RG_0RB---_1RD0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12743_02 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB1LA_0RF---_0LG0RD_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12743_03 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB1LA_0RF---_1LG0RD_1LG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12743_04 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB1LA_0RF---_1LG0RD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12743_05 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB1RF_0RF---_0LG0RD_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12743_06 : ~halts (TM_from_str "1RB0LA_0RC---_0LD0RE_1RE1LD_1LF0LF_0RA0LG_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_0RD0LE_1LE1RD_1RF0RF_0LA0RG_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12743_07 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RG_1LE0RF_0RA1RF_0RC0LF_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12743_08 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0LG_0RE0RF_1LF1RC_0LC0RA_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12743_09 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RA_1LE1LC_0RD0LF_1LG1LB_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LA_1RE1RC_0LD0RF_1RG1RB_0RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12743_10 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RA_1LE1LC_1RB0LF_1LG1LB_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LA_1RE1RC_1LB0RF_1RG1RB_0RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12743_11 : ~halts (TM_from_str "1RB0LA_0RC0LB_1LD1RF_1LE---_0RA1RB_0RG1RD_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12743_12 : ~halts (TM_from_str "1RB0LA_0RC0LB_1LD1RF_1LE0RG_0RA1RB_0RD1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12743_13 : ~halts (TM_from_str "1RB0LA_0RC0LE_0LD1RE_1LA0RB_0RD1RF_0LG---_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12743_14 : ~halts (TM_from_str "1RB0LA_0RC0RA_0RD0LC_0LE0RG_1LF1LB_1RD1LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
