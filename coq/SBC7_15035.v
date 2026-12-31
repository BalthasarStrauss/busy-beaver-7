(* SBC7_15035.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15035) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15035_00 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RB0LD_1LA0LD_1RA0LB_0RB0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15035_01 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_0LB1LA_1RA0RG_0RB---_0LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15035_02 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_0LB1LA_1RA1RG_0RB---_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15035_03 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_1LB1LA_1RG1RA_0LE0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15035_04 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_1LB1LA_1RG1RA_0LG0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15035_05 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RE0LD_1LA---_1RB1LF_0LG1LF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_0LE0RD_1RA---_1LB1RF_0RG1RF_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15035_06 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RE1LD_1LA---_1RG0LD_0LB1LF_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_0LE1RD_1RA---_1LG0RD_0RB1RF_0LF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15035_07 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LA0RD_0RG0LC_1RC---_1LE1LG_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15035_08 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LC_1RB0LC_1RA0LB_0RG---_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15035_09 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LC_1RB0LC_1RA0LC_0RG---_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15035_10 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LC_1RB0LC_1RA0LG_0RG---_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15035_11 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LC_1RB0LC_1RA1LG_0RG---_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15035_12 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1LB_1RB0LE_0LF0RA_0RG1LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD1RB_1LB0RE_0RF0LA_0LG1RC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_15035_13 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LE0RD_1RA0LC_1LD1LG_1LC1RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RE0LD_1LA0RC_1RD1RG_1RC1LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15035_14 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LG0LD_0RE0LB_1LD1RA_0RB0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
