(* SBC7_13080.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13080) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_13080_00 : ~halts (TM_from_str "1RB---_1LB1RC_0LD0RC_0LE0RE_1RG1RF_1LF1LC_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_0RD0LC_0RE0LE_1LG1LF_1RF1RC_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13080_01 : ~halts (TM_from_str "1RB---_1LC---_1LD0RD_0LE0RD_1RF1LG_0RC0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC---_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13080_02 : ~halts (TM_from_str "1RB---_1LC---_1RF0LD_0LE0RC_0RC0LB_1LE0RG_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC---_1LF0RD_0RE0LC_0LC0RB_1RE0LG_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13080_03 : ~halts (TM_from_str "1RB---_1LC---_1RF0LD_0LE0RD_0RC0LB_1LE0RG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC---_1LF0RD_0RE0LD_0LC0RB_1RE0LG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13080_04 : ~halts (TM_from_str "1RB---_1LC0LA_0LE0RD_0RB0RC_1RD1LF_1RE0LG_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RE0LD_0LB0LC_1LD1RF_1LE0RG_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13080_05 : ~halts (TM_from_str "1RB---_1LC0LC_0RF1LD_0LE0LB_1LF0RG_1RG0LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0LF1RD_0RE0RB_1RF0LG_1LG0RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13080_06 : ~halts (TM_from_str "1RB---_1LC0LC_1LD1LD_0LE0LB_1LF0RG_0RG0LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_1RD1RD_0RE0RB_1RF0LG_0LG0RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13080_07 : ~halts (TM_from_str "1RB---_1LC0LC_1LG1LD_0LE0LB_1LF0RG_0RG0LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_1RG1RD_0RE0RB_1RF0LG_0LG0RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13080_08 : ~halts (TM_from_str "1RB---_1LC0LC_1RE1RD_0RG1LB_0LF0RA_1LC1LC_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13080_09 : ~halts (TM_from_str "1RB---_1LC0LC_1RF0RD_0LD1LE_1LC1LA_1RD1RG_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13080_10 : ~halts (TM_from_str "1RB---_1LC0LD_0RA1LA_0LG1LE_1RF0LF_0RD1RD_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0LA1RA_0RG1RE_1LF0RF_0LD1LD_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13080_11 : ~halts (TM_from_str "1RB---_1LC0LD_0RB1RC_1LE1RF_0LF0LC_0RG0RA_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13080_12 : ~halts (TM_from_str "1RB---_1LC0LD_0RE0LD_1RE1RG_0LF0RA_1LD1LD_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13080_13 : ~halts (TM_from_str "1RB---_1LC0LD_0RE0LD_1RE1RG_0LF0RA_1LD1LD_0RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13080_14 : ~halts (TM_from_str "1RB---_1LC0LD_1LA1LD_1LE1RE_1LF1LF_0LB0RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_1RA1RD_1RE1LE_1RF1RF_0RB0LG_1LB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
