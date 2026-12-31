(* SBC7_20064.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20064) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20064_00 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD1RC_1LF1LE_0LG0LD_0RA---_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD1LC_1RF1RE_0RG0RD_0LA---_1RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20064_01 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD1RD_0RB0LE_1LG1LD_0LD---_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20064_02 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD1RD_0RB0LE_1LG1LD_1RC---_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_20064_03 : ~halts (TM_from_str "1RB1RB_1RC0RF_1RD0RD_0LE---_1RF1LF_0RG0LF_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=001 d1=011 d1a=01 *)
Lemma sbc7_20064_04 : ~halts (TM_from_str "1RB1RB_1RC0RF_1RD1LB_1RE1RC_1RF0LE_1LG0RA_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B A [0] [1] [0] [1] [0;0;1] [0;1;1] [0;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=001 d1=011 d1a=01 *)
Lemma sbc7_20064_05 : ~halts (TM_from_str "1RB1RB_1RC0RF_1RD1LD_1RE0RF_1RF0LE_1LG0RA_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B A [0] [1] [0] [1] [0;0;1] [0;1;1] [0;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20064_06 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LC0LD_0LE1LD_1RF1RB_1RA---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20064_07 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LC0LD_0LE1LD_1RF1RB_1RE---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20064_08 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD0RA_0LF0LE_---0LC_1LB1LD_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20064_09 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD0RA_0LF0LE_---0LC_1LB1LD_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20064_10 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD0RA_0LF0LE_---0LC_1RG1LB_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_20064_11 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD0RA_0LF0LE_0RC0LC_1RE1LE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20064_12 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD0RA_0LF0LE_1LB0LC_0RB---_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20064_13 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD0RA_0LF0LE_1LE0LC_1RA1RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A G [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20064_14 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD0RA_1LE0LD_0LA0LF_0LC0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LG_1RD0LA_1RE0RD_0RA0RF_0RC0RE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
