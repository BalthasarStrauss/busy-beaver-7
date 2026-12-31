(* SBC7_20329.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20329) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20329_00 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RA0LD_1LE1LC_1RA1RC_1RB---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20329_01 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RA0LD_1LE1LC_1RA1RC_1RB---_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20329_02 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RA0LD_1LE1LC_1RA1RG_1RB---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1111 *)
Lemma sbc7_20329_03 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RA0LD_1LE1LC_1RE1RC_1RB---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1111 *)
Lemma sbc7_20329_04 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RA0LD_1LE1LC_1RE1RC_1RB---_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20329_05 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RD0LB_1LC1RE_1RF0RA_0RC0RE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_20329_06 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RE1LD_0LB0LB_1RA0RE_0LB0RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20329_07 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0RF_1LE1RD_1RA0LF_0RG0LD_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=100110 d1=100100 d1a=- *)
Lemma sbc7_20329_08 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1LE_1RE1LC_0LA0RF_1RG0LC_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0RD1RE_1LE1RC_0RA0LF_1LG0RC_0LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D A [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1;0] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20329_09 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1RF_0LE0LE_0LA1LE_1RD0RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20329_10 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1RF_0LG0LE_0LA1LE_1RD0RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20329_11 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1RF_1LF0LE_0LA1LE_1RD0RG_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20329_12 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1RF_1RB0LE_0LA1LE_1RD0RG_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20329_13 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1RF_1RC0LE_0LA1LE_1RD0RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20329_14 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0RF_1LE1LB_0LA0LG_1LG1RC_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0LD0LF_1RE1RB_0RA0RG_1RG1LC_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [0] [1;0] [0] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.
