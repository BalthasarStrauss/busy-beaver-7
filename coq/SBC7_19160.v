(* SBC7_19160.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19160) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19160_00 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_1LE1LE_1LB0LD_1RA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19160_01 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_1LE1LE_1LB0LD_1RA1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19160_02 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1LF_0LA0RE_0LC1RG_0LE1LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB1RF_0RA0LE_0RC1LG_0RE1RD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19160_03 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1LF_0LE0LD_1LC1LG_0RB1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB1RF_0RE0RD_1RC1RG_0LB1LF_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19160_04 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RA_0LE1LD_1RB1RA_1RE0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19160_05 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RF_1RC0LE_1LD1RE_1RA0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19160_06 : ~halts (TM_from_str "1RB0RF_1RC0LD_1RD0LC_1LE1RG_1LC1RF_---0RD_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19160_07 : ~halts (TM_from_str "1RB0RF_1RC0LD_1RD0RG_1LB0LE_0RG1RF_1LB---_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19160_08 : ~halts (TM_from_str "1RB0RF_1RC0LE_0LD---_1LF0LE_0RD1LD_1LG1RA_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19160_09 : ~halts (TM_from_str "1RB0RF_1RC0LE_0LD---_1LF0LE_0RD1LD_1LG1RA_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19160_10 : ~halts (TM_from_str "1RB0RF_1RC0LE_0LD0RB_1RF1LC_1LC1RD_0RE1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19160_11 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD1LB_1LB1RE_1RF0LC_0RD1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19160_12 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0LG_1LE0RE_1LA1RF_0RD0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0RG_1RE0LE_1RA1LF_0LD0RC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19160_13 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0RD0LF_0LD0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0LD0RF_0RD0LG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19160_14 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LB0LD_0RD0LF_0LD0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RB0RD_0LD0RF_0RD0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
