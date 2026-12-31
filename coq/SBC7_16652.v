(* SBC7_16652.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16652) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16652_00 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD1RA_---0LE_1LF1LB_0RE0LG_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [0] [0] [1;0] [0] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16652_01 : ~halts (TM_from_str "1RB1RB_1RC0RG_0LD---_1RE1LD_1RA0LF_1RG0LD_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16652_02 : ~halts (TM_from_str "1RB1RB_1RC0RG_0LD0LD_0LE1LD_1RF1RB_1RA---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16652_03 : ~halts (TM_from_str "1RB1RB_1RC0RG_0LD1RE_1RF0LC_1LD---_1RA0RA_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16652_04 : ~halts (TM_from_str "1RB1RB_1RC0RG_0LD1RE_1RF0LC_1LD---_1RG1RA_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=101 *)
Lemma sbc7_16652_05 : ~halts (TM_from_str "1RB1RB_1RC0RG_0RD0LD_1LE0RA_0LF1RB_1LA0LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B C [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16652_06 : ~halts (TM_from_str "1RB1RB_1RC0RG_0RD0RD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16652_07 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LC1LD_1RF0LE_0LB0RD_---0RA_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LG_1RC1RD_1LF0RE_0RB0LD_---0LA_1RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16652_08 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD0LE_1RC0LC_1LD1RF_0RA0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16652_09 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD0LE_1RC0LC_1LD1RF_0RA0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16652_10 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD0LE_1RF0LC_1LD0RC_1LG0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16652_11 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD0LE_1RF0LC_1LD0RE_1LG0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16652_12 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD1LE_1RC0LC_0RD1RF_0RA0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16652_13 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD1LE_1RC0LC_0RD1RF_0RE0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16652_14 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD1LE_1RC0LC_0RD1RF_1LG0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
