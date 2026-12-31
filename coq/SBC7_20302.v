(* SBC7_20302.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20302) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20302_00 : ~halts (TM_from_str "1RB1RF_0RC1RC_0RD0RB_1RE0LF_0LD---_1LG0LA_1LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20302_01 : ~halts (TM_from_str "1RB1RF_0RC1RC_0RD0RB_1RE0LF_0LD---_1LG1LG_1LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20302_02 : ~halts (TM_from_str "1RB1RF_0RC1RC_1RD0RB_0RE0LF_0LF---_0LF1LG_1LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20302_03 : ~halts (TM_from_str "1RB1RF_0RC1RC_1RD0RB_0RE0LF_0RF---_0LF1LG_1LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20302_04 : ~halts (TM_from_str "1RB1RF_0RC1RC_1RD0RB_1RE0LF_0LA---_0LD1LG_1LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20302_05 : ~halts (TM_from_str "1RB1RF_0RC1RC_1RD0RB_1RE0LF_0LD---_---1LG_1LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20302_06 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA0LG_0RE1RB_1LF0RA_1LC---_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C E B [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20302_07 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA0LG_0RE1RD_1LF0RA_1LC---_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20302_08 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1LF_1RE---_1LF1RF_0RG0LC_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20302_09 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1LF_1RE0RG_1LF1RF_0RD0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20302_10 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1LF_1RE0RG_1LF1RF_0RD0LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_20302_11 : ~halts (TM_from_str "1RB1RF_0RC1RD_1RD1LD_1LC1LE_1RG0RA_---1RB_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1LD1RD_1RC1RE_1LG0LA_---1LB_0RC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [1] [1;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20302_12 : ~halts (TM_from_str "1RB1RF_0RC1RE_0LD---_0LB0RG_1LF1LD_1RD0LE_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20302_13 : ~halts (TM_from_str "1RB1RF_0RC1RE_1LD0RA_1RB1LE_1RC0LE_0RD0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_20302_14 : ~halts (TM_from_str "1RB1RF_0RC1RE_1LD0RF_1LE1LG_1LA0RB_1LC1LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LE_1RD0LF_1RE1RG_1RA0LB_1RC1RF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F C [1] [1] [0;1;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.
