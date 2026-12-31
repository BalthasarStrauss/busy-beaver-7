(* SBC7_14603.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14603) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14603_00 : ~halts (TM_from_str "1RB0RC_0LA0RA_1LD1RF_0LE1RG_0LF0RC_1RF1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14603_01 : ~halts (TM_from_str "1RB0RC_0LA0RA_1LD1RF_0LE1RG_0LF1RB_1RF1RD_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14603_02 : ~halts (TM_from_str "1RB0RC_0LA0RB_0LD---_1RE1LG_0RF0LC_1LC0RB_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LB_0RD---_1LE1RG_0LF0RC_1RC0LB_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14603_03 : ~halts (TM_from_str "1RB0RC_0LA0RB_0LD---_1RE1LG_0RF0LC_1LC0RB_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LB_0RD---_1LE1RG_0LF0RC_1RC0LB_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14603_04 : ~halts (TM_from_str "1RB0RC_0LA0RB_0LD1RG_1RE0LE_0RF1LC_1LC1RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14603_05 : ~halts (TM_from_str "1RB0RC_0LA0RB_0LD1RG_1RE0LE_0RF1LC_1LC1RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_14603_06 : ~halts (TM_from_str "1RB0RC_0LA0RB_0RD---_1LC1RE_0LF0RG_1LG1RF_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14603_07 : ~halts (TM_from_str "1RB0RC_0LA0RB_0RD---_1LE1RA_0LF1RD_0LG1LG_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14603_08 : ~halts (TM_from_str "1RB0RC_0LA0RB_0RD---_1LE1RA_0LF1RD_1RE0LG_1LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_14603_09 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD---_1RD1RE_1LF0RA_0RD0LG_0LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14603_10 : ~halts (TM_from_str "1RB0RC_0LA0RB_1RD0LE_1LC0RB_1LF0RA_1LC0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LB_1LD0RE_1RC0LB_1RF0LA_1RC0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14603_11 : ~halts (TM_from_str "1RB0RC_0LA0RB_1RD1LE_0RE1RB_0LF0LG_1LC0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LB_1LD1RE_0LE1LB_0RF0RG_1RC0RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14603_12 : ~halts (TM_from_str "1RB0RC_0LA0RC_0LD---_1RE1LG_0RF0LC_1LC0RB_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LC_0RD---_1LE1RG_0LF0RC_1RC0LB_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14603_13 : ~halts (TM_from_str "1RB0RC_0LA0RC_0LD1RG_1RE0LE_0RF1LC_1LC1RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14603_14 : ~halts (TM_from_str "1RB0RC_0LA0RC_0LD1RG_1RE0LE_0RF1LC_1LC1RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
