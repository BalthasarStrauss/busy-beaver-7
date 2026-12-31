(* SBC7_12720.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12720) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12720_00 : ~halts (TM_from_str "1RB---_1LC0LC_1LF1LD_0LE0LB_1LF0RG_1RE0LA_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_1RF1RD_0RE0RB_1RF0LG_1LE0RA_1LE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12720_01 : ~halts (TM_from_str "1RB---_1LC0LC_1RB1RD_0RE0LD_1LB1RF_0RG1RA_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12720_02 : ~halts (TM_from_str "1RB---_1LC0LC_1RE1RD_0RG1LB_0LF0RA_1LC0RE_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12720_03 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1RB_1RB0RE_1RF1LG_0RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RE1LB_1LB0LE_1LF1RG_0LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12720_04 : ~halts (TM_from_str "1RB---_1LC0LD_0LF1LD_0RE0LF_0LG0RC_1RD1LE_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RF1RD_0LE0RF_0RG0LC_1LD1RE_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12720_05 : ~halts (TM_from_str "1RB---_1LC0LD_0RE0LD_1RE1RG_0LF0RA_1LD0RE_0RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12720_06 : ~halts (TM_from_str "1RB---_1LC0LD_0RF0LD_0LE1RG_1RF1RB_1LG0RA_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12720_07 : ~halts (TM_from_str "1RB---_1LC0LD_0RF0LD_1LE1RG_1RF0LD_0LD0RA_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12720_08 : ~halts (TM_from_str "1RB---_1LC0LD_0RF0LD_1LE1RG_1RF0LD_1LG0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_12720_09 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0LB_0LG0RE_1RF1RA_1RD1RC_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12720_10 : ~halts (TM_from_str "1RB---_1LC0LD_1RD1LA_0LG1LE_1RF0LG_1LC1RD_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_1LD1RA_0RG1RE_1LF0RG_1RC1LD_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12720_11 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_1LC1RF_0LD0RA_1LD0RG_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12720_12 : ~halts (TM_from_str "1RB---_1LC0LD_1RF0LD_0RE1RF_0LB0RA_0RG0RA_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12720_13 : ~halts (TM_from_str "1RB---_1LC0LD_1RG0LD_0LE1RE_0RF1RA_0RG0LF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12720_14 : ~halts (TM_from_str "1RB---_1LC0LE_0RC1RD_1LE0RD_0LF0LA_0RB1LG_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0LC1LD_1RE0LD_0RF0RA_0LB1RG_0RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
