(* SBC7_16658.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16658) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16658_00 : ~halts (TM_from_str "1RB1RC_0LA---_0RD1RE_1LE1RG_0LF0RC_1RB0LC_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_16658_01 : ~halts (TM_from_str "1RB1RC_0LA---_1LD0RE_1RF1LE_1RA0LC_0RD0LG_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D F [0] [0] [0] [0] [1;0] [1;1] [0;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16658_02 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RF_0LF0RE_0RG0LC_1RG1RB_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16658_03 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RG_0LF0RE_0RC0LC_1RE0RB_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16658_04 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RG_0LF0RE_0RC0LC_1RE0RB_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16658_05 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RG_0LF0RE_0RC0LC_1RE1LD_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16658_06 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RG_0LF0RE_0RC0LC_1RE1RC_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16658_07 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RG_1RA0RE_0RC0LF_1LC---_0RD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C G E [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16658_08 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0RG_0LE0LE_0LF1LE_1RG1RC_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16658_09 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0RG_0LE0RF_1RD1LE_1LG1LD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16658_10 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0RG_1LE0RA_1RD0LF_0RG0LD_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16658_11 : ~halts (TM_from_str "1RB1RC_0LA---_1RD1LE_0RE0LG_1LF1LB_0LC0RD_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1LD1RE_0LE0RG_1RF1RB_0RC0LD_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_16658_12 : ~halts (TM_from_str "1RB1RC_0LA---_1RD1LG_1RE0RD_1LF0RA_0LA0LC_1LF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C D [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16658_13 : ~halts (TM_from_str "1RB1RC_0LA---_1RD1RG_1LE1RF_1RA0LD_1LE0RC_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16658_14 : ~halts (TM_from_str "1RB1RC_0LA0LA_0RD0LC_1LE1RF_1LA---_0RG0RE_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
