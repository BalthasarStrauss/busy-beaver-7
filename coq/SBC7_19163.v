(* SBC7_19163.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19163) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19163_00 : ~halts (TM_from_str "1RB0RF_1RC0LF_0RD1LE_1LE1RB_0LB0RA_0RD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19163_01 : ~halts (TM_from_str "1RB0RF_1RC0LF_0RD1LE_1LE1RB_0LB0RA_0RD1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_19163_02 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD0RA_1LF0LE_---1RD_0LA0LG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RF_1RD0LA_1RF0RE_---1LD_0RA0RG_1RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D F [0] [1] [1;1;0] [1] [1;0;1;0;1;1] [1;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19163_03 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD0RF_0RB0LE_1LB1RD_0LD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RF_1RD0LF_0LB0RE_1RB1LD_0RD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19163_04 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD1RE_0LE0LE_1RF0LB_0RC1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19163_05 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD0LC_1LE1RG_1LC1RF_0LF0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19163_06 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD0LG_1LE---_1RG0LF_1LE1LB_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_19163_07 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD0RG_0LE---_0RG1RF_1LB0LE_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19163_08 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD0RG_0LE---_0RG1RF_1LB0LE_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19163_09 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD0RG_1LE---_0RG1RF_1LB0LE_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_19163_10 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD1RG_0LE0LF_0LA1RE_1LD1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_19163_11 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD1RG_0LE1LF_0LA1RE_1LD1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1000 d1a=- *)
Lemma sbc7_19163_12 : ~halts (TM_from_str "1RB0RF_1RC0LG_0LD1RA_1LB1LE_0LF0RE_1LC1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C B [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19163_13 : ~halts (TM_from_str "1RB0RF_1RC0RA_0LD---_1RF0LE_0RG0LF_0RG1LB_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_19163_14 : ~halts (TM_from_str "1RB0RF_1RC0RA_0LD1LC_1LE1LD_1RB0LB_1RB1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_0RD1RC_1RE1RD_1LB0RB_1LB1LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
