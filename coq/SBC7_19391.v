(* SBC7_19391.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19391) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19391_00 : ~halts (TM_from_str "1RB1LC_0LA0LE_1RD0LB_1RF0RE_0RD0LG_1RB0RA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_19391_01 : ~halts (TM_from_str "1RB1LC_0LA0LE_1RD0RF_1LB1RE_1RC0LF_0RD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19391_02 : ~halts (TM_from_str "1RB1LC_0LA0LE_1RD1RE_1RF0RE_0RD1LG_1RB0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19391_03 : ~halts (TM_from_str "1RB1LC_0LA0LE_1RD1RE_1RF0RE_0RD1LG_1RB0RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19391_04 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD---_1LB0RE_1RD0RE_1LG0LB_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD---_1RB0LE_1LD0LE_1RG0RB_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19391_05 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD---_1LF0RE_1RD0RE_1LG0LG_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD---_1RF0LE_1LD0LE_1RG0RG_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19391_06 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD---_1RE0RD_1LB0RD_1LG0LB_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD---_1LE0LD_1RB0LD_1RG0RB_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19391_07 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD---_1RE0RD_1LF0RD_1LG0LG_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD---_1LE0LD_1RF0LD_1RG0RG_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19391_08 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD---_1RG1LE_1LF0RF_0LD0LC_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD---_1LG1RE_1RF0LF_0RD0RC_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19391_09 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD0RG_1LF1RE_1RC0RB_0LB1LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD0LG_1RF1LE_1LC0LB_0RB1RD_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B F [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19391_10 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD0RG_1LF1RE_1RC0RB_0LB1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD0LG_1RF1LE_1LC0LB_0RB1RD_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B F [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19391_11 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD1RF_1LE0RE_1RC0LE_1LG---_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD1LF_1RE0LE_1LC0RE_1RG---_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19391_12 : ~halts (TM_from_str "1RB1LC_0LA0LF_1LD---_0RE1RE_1RF0RE_0LG0RD_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_1RD---_0LE1LE_1LF0LE_0RG0LD_1RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F G [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_19391_13 : ~halts (TM_from_str "1RB1LC_0LA0LF_1LD0RE_0RC1LG_1LF1RD_1LE1LB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_1RD0LE_0LC1RG_1RF1LD_1RE1RB_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F B [1] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19391_14 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RC0RD_1RE---_1LF0RG_0RD1LA_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LC0LD_1LE---_1RF0LG_0LD1RA_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
