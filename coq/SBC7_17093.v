(* SBC7_17093.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17093) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17093_00 : ~halts (TM_from_str "1RB1RE_1LC1RG_0RA0LD_1LE---_1RF0LF_0LC0RA_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_0LA0RD_1RE---_1LF0RF_0RC0LA_1RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17093_01 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RF1LD_1RA0LB_---1LC_1RB0RF_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17093_02 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1LC_1RD1RE_1RF0RG_0LF0LC_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17093_03 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1LC_1RG1RE_1RF0RG_0LF0LC_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17093_04 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_0RG0RF_0LD0RA_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17093_05 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_0RG0RF_0LE0RA_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17093_06 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_0RG0RF_1RA0RA_0LB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17093_07 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_0RG0RF_1RA0RA_0LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17093_08 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_0RG0RF_1RA0RA_0LB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17093_09 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_0RG0RF_1RA0RA_0LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17093_10 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_0RG0RF_1RA0RA_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17093_11 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_0RG0RF_1RA0RA_1LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17093_12 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_0RG0RF_1RA0RA_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17093_13 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_0RG0RF_1RA0RA_1LE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17093_14 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_0RG0RF_1RA0RA_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
