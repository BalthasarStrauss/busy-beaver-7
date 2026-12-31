(* SBC7_14701.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14701) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_14701_00 : ~halts (TM_from_str "1RB0RC_1RC0LG_1LD1RF_1LB0LE_0RD0RF_1LA0RA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [0] [1] [1;1;0] [1] [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14701_01 : ~halts (TM_from_str "1RB0RC_1RC0LG_1RD1LG_1LE1RE_0RA0LF_1RB1LE_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A D [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14701_02 : ~halts (TM_from_str "1RB0RC_1RC0LG_1RD1RF_0LE0LD_0LA1LE_1RG0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14701_03 : ~halts (TM_from_str "1RB0RC_1RC0RA_0RD0RG_1LE1RF_0LF---_1LA0LF_1LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14701_04 : ~halts (TM_from_str "1RB0RC_1RC0RA_0RD1RE_1LE1RF_0LF---_1RG0LC_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_14701_05 : ~halts (TM_from_str "1RB0RC_1RC0RA_1LD1LG_0LF0RE_1RB0LD_1LE1LF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LA_1RD1RG_0RF0LE_1LB0RD_1RE1RF_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14701_06 : ~halts (TM_from_str "1RB0RC_1RC0RA_1RD0LE_0LC---_1RF1LE_0LB1RG_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14701_07 : ~halts (TM_from_str "1RB0RC_1RC0RA_1RD0LE_0LC---_1RG0LF_1LE1RF_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=011010 d1=101010 d1a=101 *)
Lemma sbc7_14701_08 : ~halts (TM_from_str "1RB0RC_1RC0RA_1RD0LE_1LC1LG_1LD1LF_---0LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LA_1LD0RE_1RC1RG_1RD1RF_---0RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [1] [0] [0;1] [0] [0;1;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14701_09 : ~halts (TM_from_str "1RB0RC_1RC0RD_0LB---_0RE1LF_1LF1RG_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14701_10 : ~halts (TM_from_str "1RB0RC_1RC0RD_0LD0LF_1LE0RE_1LA0LG_1LD0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LD_0RD0RF_1RE0LE_1RA0RG_1RD0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14701_11 : ~halts (TM_from_str "1RB0RC_1RC0RD_0RD0LD_1LE1RF_1LA0RC_0RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14701_12 : ~halts (TM_from_str "1RB0RC_1RC0RD_0RD0LD_1LE1RF_1LA0RC_0RE1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14701_13 : ~halts (TM_from_str "1RB0RC_1RC0RD_1LD0LC_1LE0RE_1LA0RF_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LD_1RD0RC_1RE0LE_1RA0LF_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14701_14 : ~halts (TM_from_str "1RB0RC_1RC0RD_1LD1LB_0LE1RA_1RC1LF_0LG0RA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
