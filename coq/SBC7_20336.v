(* SBC7_20336.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20336) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20336_00 : ~halts (TM_from_str "1RB1RF_1RC0RB_1RD0LA_1RE1LA_0LD---_1RG1LF_1LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20336_01 : ~halts (TM_from_str "1RB1RF_1RC0RB_1RD0LA_1RE1LA_0LF---_1RG1LF_1LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20336_02 : ~halts (TM_from_str "1RB1RF_1RC0RB_1RD0LA_1RE1LA_1LC---_1RG1LF_1LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20336_03 : ~halts (TM_from_str "1RB1RF_1RC0RB_1RD0RG_0RE1LA_1LF---_1RG1LF_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20336_04 : ~halts (TM_from_str "1RB1RF_1RC0RB_1RD0RG_1RE1LA_0LD---_0RG1LF_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20336_05 : ~halts (TM_from_str "1RB1RF_1RC0RB_1RD0RG_1RE1LA_0LF---_1RG1LF_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20336_06 : ~halts (TM_from_str "1RB1RF_1RC0RB_1RD1RG_1RE1LA_0LD---_0RG1LF_1LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20336_07 : ~halts (TM_from_str "1RB1RF_1RC0RC_1LD0LC_1RE1LC_---0RA_0LC0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20336_08 : ~halts (TM_from_str "1RB1RF_1RC0RC_1LD0LC_1RE1LC_---0RA_1RG0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20336_09 : ~halts (TM_from_str "1RB1RF_1RC0RC_1LD1RF_1LG0LE_0LA1LE_1RD0RB_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20336_10 : ~halts (TM_from_str "1RB1RF_1RC0RC_1LD1RF_1LG0LE_0LA1LE_1RD0RB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20336_11 : ~halts (TM_from_str "1RB1RF_1RC0RC_1RD1RF_0LE---_0LA1LE_0RG0RB_1LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20336_12 : ~halts (TM_from_str "1RB1RF_1RC0RD_0LB---_0RE1RG_1LF0RA_1LG1LF_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20336_13 : ~halts (TM_from_str "1RB1RF_1RC0RD_0LD---_0RE1RE_1LF0RA_1RE0LG_0LD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20336_14 : ~halts (TM_from_str "1RB1RF_1RC0RD_0LD---_0RE1RE_1LF0RA_1RE0LG_0LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
