(* SBC7_12670.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12670) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12670_00 : ~halts (TM_from_str "1RB---_1LC0RG_0RD0LC_1RE1LE_0LF0LE_1LA1LB_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LD0RC_1LE1RE_0RF0RE_1RA1RB_0RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12670_01 : ~halts (TM_from_str "1RB---_1LC0RG_0RD1LC_1RF0LE_1LD1RC_1LC0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12670_02 : ~halts (TM_from_str "1RB---_1LC0RG_0RD1LD_1LE1LF_0LB0LD_1LG0RE_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LD1RD_1RE1RF_0RB0RD_1RG0LE_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12670_03 : ~halts (TM_from_str "1RB---_1LC0RG_1LB0LD_0LE0RF_1RF0LF_0RA1RG_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12670_04 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1LB_1RE0LE_0LF1RE_0LD1RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12670_05 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_0RB0LD_1RF1RD_0RA0RE_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=1111 *)
Lemma sbc7_12670_06 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_0LE0RF_1RE1RD_0LG0LB_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12670_07 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_0RE1LD_1RF0LC_0LC0RA_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12670_08 : ~halts (TM_from_str "1RB---_1LC0RG_1RB0LD_1LE0RB_1RF0LD_0LD0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_12670_09 : ~halts (TM_from_str "1RB---_1LC0RG_1RD0LC_0LE1LB_1LF0LD_1LA0RD_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LD0RC_0RE1RB_1RF0RD_1RA0LD_1LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C B [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12670_10 : ~halts (TM_from_str "1RB---_1LC0RG_1RD0LD_1LE0LF_1RF0RG_0LD0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12670_11 : ~halts (TM_from_str "1RB---_1LC0RG_1RE1RD_0RC0LD_1LF0RA_0RF0LB_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12670_12 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE1RD_0LB0LB_0LB0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12670_13 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE1RF_0LB0RA_0RG0RA_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12670_14 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE1RF_1LF0RA_0RG0RA_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
