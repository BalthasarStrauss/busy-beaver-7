(* SBC7_18976.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18976) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=011 *)
Lemma sbc7_18976_00 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LF1RD_0RB1LE_---0LC_1RF1LC_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18976_01 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LG0RA_0LE---_0RF0LF_0RB1LC_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18976_02 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LG0RA_0LE---_0RF1LC_0RB1RD_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18976_03 : ~halts (TM_from_str "1RB0RD_1LC1RG_0RC1RD_0LD1LE_1LA0LF_0LC---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18976_04 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RD0LC_0RE1LG_0LB1RF_0RG---_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18976_05 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RD0LC_0RE1RF_0LB1RF_0RG---_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=11110 d1a=11 *)
Lemma sbc7_18976_06 : ~halts (TM_from_str "1RB0RD_1RC---_0RD0RA_1LE1RG_1LF0RC_0LG1LF_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [1;1] [0] [0;0;1;1;0] [1;1;1;1;0] [1;1;1;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18976_07 : ~halts (TM_from_str "1RB0RD_1RC---_1LA0LE_1RC1LE_0LF0RG_1RD0LD_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18976_08 : ~halts (TM_from_str "1RB0RD_1RC---_1LD0RF_0LA0LE_0RA1LF_1LG0RD_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_1RD0LF_0RA0RE_0LA1RF_1RG0LD_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18976_09 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1RF_0LE1LE_0LG0RF_0RG0LC_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18976_10 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0LD_0RE0RG_1LF1RC_0LC0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18976_11 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0LE_1LC0RG_0RG0LF_0RC0LC_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G D [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18976_12 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1LE_1RE1RG_0LE0LF_1RC1LF_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18976_13 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1RA_0RE0RC_1RF0LF_1LE1LG_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18976_14 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1RA_0RE0RC_1RF0LG_1LE1RC_1LE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
