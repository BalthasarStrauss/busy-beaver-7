(* SBC7_18131.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18131) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18131_00 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_1LC0RF_0LA1LA_0RG0RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18131_01 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_1LC0RF_0LA1LA_0RG0RB_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18131_02 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_1LC0RF_0LA1LA_1RG0RB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18131_03 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_1LC1RF_0LA0LD_0RG---_1LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18131_04 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_1LC1RF_0LA0RF_0RG0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A B C [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18131_05 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_1LC1RF_0LA0RF_0RG0RB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18131_06 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_1LC1RF_0LA0RF_0RG0RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18131_07 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_1LC1RG_0LA0RF_1LF0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18131_08 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RF_0LB1LB_0LA0RG_1RB0RE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18131_09 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RF_1LD0LB_0LA---_0RG1RB_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18131_10 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RF_1LE---_0LA0LF_0RG0RB_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18131_11 : ~halts (TM_from_str "1RB0LB_0RC1LG_1RD0LE_1LC1RE_0RF0RB_1RA---_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18131_12 : ~halts (TM_from_str "1RB0LB_0RC1RB_1LD1RE_0LA0RF_0RD0LF_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18131_13 : ~halts (TM_from_str "1RB0LB_0RC1RB_1LD1RE_0LA0RF_0RD0RG_0RC0LF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18131_14 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA---_0RF1RG_0LA0RB_0LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
