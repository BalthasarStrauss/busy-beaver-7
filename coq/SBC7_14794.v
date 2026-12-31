(* SBC7_14794.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14794) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14794_00 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LD1RG_0RF1RE_1LB0RF_0RC0LE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14794_01 : ~halts (TM_from_str "1RB0RD_1RC1LE_0LD0RF_0RG0LB_1LB1RA_1RB1RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E D [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14794_02 : ~halts (TM_from_str "1RB0RD_1RC1LE_0RD0LF_1RE---_1LC0RA_0LG0LC_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14794_03 : ~halts (TM_from_str "1RB0RD_1RC1LE_0RD0LF_1RE---_1LC0RA_0LG0RF_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14794_04 : ~halts (TM_from_str "1RB0RD_1RC1LE_0RD0LF_1RE---_1LC0RA_0LG1RF_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14794_05 : ~halts (TM_from_str "1RB0RD_1RC1LE_0RD0LF_1RE---_1LC0RA_1LG0LC_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14794_06 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LA0RF_0RE0RD_1LF0LG_0LC---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RE_1RA0LF_0LE0LD_1RF0RG_0RC---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14794_07 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LA1LA_0RE0RD_1LF0LG_0LC---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RE_1RA1RA_0LE0LD_1RF0RG_0RC---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14794_08 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LA1RC_---0RC_0LG0LF_1RG0LB_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RE_1RA1LC_---0LC_0RG0RF_1LG0RB_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_14794_09 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LD0LG_1LF1LB_0LC1RE_0RA---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RE_1RD0RG_1RF1RB_0RC1LE_0LA---_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14794_10 : ~halts (TM_from_str "1RB0RD_1RC1LF_0RD---_0RE0LE_1LA0RG_1LE0LG_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_0LD---_0LE0RE_1RA0LG_1RE0RG_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A F [0] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14794_11 : ~halts (TM_from_str "1RB0RD_1RC1LF_0RD0LE_1LE0RE_0LB1LA_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_0LD0RE_1RE0LE_0RB1RA_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14794_12 : ~halts (TM_from_str "1RB0RD_1RC1LF_0RD0LE_1LE1LG_0LB---_0LC1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_0LD0RE_1RE1RG_0RB---_0RC1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14794_13 : ~halts (TM_from_str "1RB0RD_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC1LC_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC1RC_0LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14794_14 : ~halts (TM_from_str "1RB0RD_1RC1LF_0RD0LG_1LE0RE_0LB1LA_0LC1RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_0LD0RG_1RE0LE_0RB1RA_0RC1LE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
