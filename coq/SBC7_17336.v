(* SBC7_17336.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17336) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17336_00 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_0LE1RF_---1LB_1RA1LA_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17336_01 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_0LE1RF_1LB0RD_---0RA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17336_02 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_0LE1RF_1LB0RD_---0RA_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17336_03 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_0LE1RF_1LB0RD_---1LA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17336_04 : ~halts (TM_from_str "1RB1RG_1RC0LF_0LD---_1LE0LE_1RA0RF_1LA1LD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17336_05 : ~halts (TM_from_str "1RB1RG_1RC0LF_0LD---_1LF0LE_0LA1LD_1RA0RE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17336_06 : ~halts (TM_from_str "1RB1RG_1RC0LF_0LD---_1LF0LE_0LC1LD_1RA0RE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17336_07 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD0RA_1LE---_1LB0RF_0RA0LC_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17336_08 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD0RA_1LE---_1LB0RF_0RA1LE_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17336_09 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD0RA_1LE---_1LB0RF_0RA1LE_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17336_10 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LC1RD_1RA1RE_0LB0LG_1LB1RF_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17336_11 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD---_0LG0LE_1RA1LF_1LD0RE_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD---_0RG0RE_1LA1RF_1RD0LE_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D G [1] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17336_12 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD---_1LE0LE_1RA0RF_0LC1LD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17336_13 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD---_1LE0LE_1RA0RF_1LA1LD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17336_14 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RA_1LE0LD_0RB0LD_1RE0RE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
