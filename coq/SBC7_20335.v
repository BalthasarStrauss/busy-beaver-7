(* SBC7_20335.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20335) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20335_00 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD0RE_1LC0RA_0RC1LF_0LB---_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20335_01 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD0RF_1LE0RB_0RG0LA_0LB---_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20335_02 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD0RF_1LE0RB_0RG0LA_0LB---_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_20335_03 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD0RD_0RA1LE_1LB0LF_1LE0LG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20335_04 : ~halts (TM_from_str "1RB1RF_1RC0RA_0RD1RG_0LE---_1LB0LF_1LE0LG_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B A [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=111 *)
Lemma sbc7_20335_05 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1RD_---0RE_0LA1LF_1LE0LG_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1LD_---0LE_0RA1RF_1RE0RG_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1;0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=111 *)
Lemma sbc7_20335_06 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1RD_0LG0RE_0LA1LF_1LE0LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1LD_0RG0LE_0RA1RF_1RE0RC_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1;0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20335_07 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD0LE_1RG0RE_1LF0RG_0LC---_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111010 d1=111011 d1a=111 *)
Lemma sbc7_20335_08 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD0LF_1LA1LE_1RA0LC_0RA0LG_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1;0;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] [1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20335_09 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD0LF_1LE0RC_1RA1RF_0RA1LG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F B [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20335_10 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD0LF_1LE0RC_1RE1RF_0RA1LG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F B [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0000 d1a=1011 *)
Lemma sbc7_20335_11 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD0RA_1RD0RE_1LF0LC_0LE1LG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;1;0;1] [0;0;0;0] [1;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20335_12 : ~halts (TM_from_str "1RB1RF_1RC0RB_0RD1RG_1LC0LE_1LF---_1RB1LD_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20335_13 : ~halts (TM_from_str "1RB1RF_1RC0RB_1LD0LE_1RG0LC_1LF0RG_0LC---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20335_14 : ~halts (TM_from_str "1RB1RF_1RC0RB_1RD0LA_0RE1LA_1LF---_1RG1LF_1LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
