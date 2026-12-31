(* SBC7_16627.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16627) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16627_00 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD1RE_0LE1RB_0RF1LD_0LA0RB_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16627_01 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD1RF_0LE0RB_1RB0LB_0RD1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16627_02 : ~halts (TM_from_str "1RB1RB_0RC0LG_1RD0RF_1RE1RF_1LD---_1RA1LA_1LC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16627_03 : ~halts (TM_from_str "1RB1RB_0RC0RA_0RD---_1RE0RF_1RF1RB_0LF1LG_1LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16627_04 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD1LG_1LE0LF_0RA1LC_0LE1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LA_1RD1RG_1RE0RF_0LA1RC_0RE1RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16627_05 : ~halts (TM_from_str "1RB1RB_0RC0RA_1RD0RE_1RE1RB_0LE1LF_1LC0LG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16627_06 : ~halts (TM_from_str "1RB1RB_0RC0RA_1RD0RF_1RE1RB_0LF---_0LF1LG_1LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16627_07 : ~halts (TM_from_str "1RB1RB_0RC0RA_1RD0RF_1RE1RB_0LF---_0LF1LG_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16627_08 : ~halts (TM_from_str "1RB1RB_0RC0RB_1LD1RA_0LE0LG_0LF0LF_1RC0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16627_09 : ~halts (TM_from_str "1RB1RB_0RC0RB_1LD1RA_0LE0LG_0LF0RD_1RC0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16627_10 : ~halts (TM_from_str "1RB1RB_0RC0RB_1LD1RA_0LE0LG_1RD0LF_1RC0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16627_11 : ~halts (TM_from_str "1RB1RB_0RC0RB_1LD1RA_0LE1RC_0LF0LF_1LG0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16627_12 : ~halts (TM_from_str "1RB1RB_0RC0RB_1LD1RA_0LE1RC_0LF0RD_1LG0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16627_13 : ~halts (TM_from_str "1RB1RB_0RC0RB_1LD1RA_0LE1RC_1RD0LF_1LG0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_16627_14 : ~halts (TM_from_str "1RB1RB_0RC0RB_1RD1LE_1LC0RG_1RF0RA_1LC0LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [1] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.
