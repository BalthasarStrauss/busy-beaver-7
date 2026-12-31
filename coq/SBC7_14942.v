(* SBC7_14942.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14942) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14942_00 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RE0LD_0RB0RE_0LF0RF_0LA1RD_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14942_01 : ~halts (TM_from_str "1RB0RE_1RC---_0LD1RA_1RF1LE_0LG1RF_1LC1LA_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0RD1LA_1LF1RE_0RG1LF_1RC1RA_0LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14942_02 : ~halts (TM_from_str "1RB0RE_1RC---_0RD0LF_1LE0RA_1LF0RC_0LG1RE_1RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G C E [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14942_03 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0LF_1RA1LE_0RF0RD_0LD0LG_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD0RF_1LA1RE_0LF0LD_0RD0RG_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14942_04 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0LF_1RA1LE_0RF0RD_0LD0LG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD0RF_1LA1RE_0LF0LD_0RD0RG_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14942_05 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RA_1RE1LD_0LG1RF_1RB0LA_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14942_06 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RA_1RE1LD_0LG1RF_1RB0LA_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14942_07 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RF_0LA0LE_1RF1LD_0RD0LG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14942_08 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RF_1RG0LE_0RG1LF_1RA0LC_0LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E F [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14942_09 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RG_1LE0RE_1RA1RF_0RC0LF_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14942_10 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RG_1LE0RE_1RA1RF_0RC0LF_0RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_14942_11 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1LC_1LG0LE_0LC0LF_0RF1RA_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD1RC_1RG0RE_0RC0RF_0LF1LA_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C B [1] [1] [0;0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14942_12 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RC_1RA0LC_1RF0LC_1RD0RG_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14942_13 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RE_0LE1RA_1RF0LG_0RC0RD_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14942_14 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RF_0LF0RA_0RC1RD_1RG0LE_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
