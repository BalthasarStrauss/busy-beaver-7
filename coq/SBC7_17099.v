(* SBC7_17099.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17099) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17099_00 : ~halts (TM_from_str "1RB1RE_1RC0LD_0LB1RE_0LA1LD_1RB0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17099_01 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LB0RA_1LE1RD_---1LF_1RD0LG_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RD_1RB0LA_1RE1LD_---1RF_1LD0RG_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17099_02 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LB1RE_0LA1LD_1RB0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17099_03 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD0LA_1LB0LE_0RF1RD_1RA0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_17099_04 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD0LA_1LB0LE_0RF1RD_1RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17099_05 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD0RF_1LA1RE_0RB1LE_0RG1LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_17099_06 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD0RF_1LB0LE_0RF1RD_1RA0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_17099_07 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD0RF_1LB0LE_0RF1RD_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17099_08 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD0RF_1LB0LE_0RG1RD_0LE---_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_17099_09 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD0RF_1LB0LE_0RG1RD_0LE---_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17099_10 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD0RF_1LB0LE_0RG1RD_1RA---_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_17099_11 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD1RF_1LB0LE_0RG1RD_0LG---_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17099_12 : ~halts (TM_from_str "1RB1RE_1RC0LE_0LD0RG_1RG0LE_0RC1LF_0LE0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17099_13 : ~halts (TM_from_str "1RB1RE_1RC0LE_0LD0RG_1RG1LA_0RC1LF_0LE0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17099_14 : ~halts (TM_from_str "1RB1RE_1RC0LE_0RD1LB_1LB---_1RF0LC_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
