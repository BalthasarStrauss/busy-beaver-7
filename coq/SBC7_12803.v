(* SBC7_12803.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12803) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12803_00 : ~halts (TM_from_str "1RB---_1RC1LC_1RD0RG_0RE0LD_1LF1RA_0LC1RD_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12803_01 : ~halts (TM_from_str "1RB---_1RC1LC_1RD0RG_1LE0LG_1LA1LF_0LD0LE_0RG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RC_1LD0LG_1RE0RG_1RA1RF_0RD0RE_0LG1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12803_02 : ~halts (TM_from_str "1RB---_1RC1LD_0LB0LE_1LE0RE_0LG1RF_0RD0RC_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_0RB0RE_1RE0LE_0RG1LF_0LD0LC_1RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_12803_03 : ~halts (TM_from_str "1RB---_1RC1LD_0LB1RE_1RC1LC_0RC1RF_0RG0RA_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C G [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12803_04 : ~halts (TM_from_str "1RB---_1RC1LD_0RD0LG_1LE0RF_0LB1LA_0LB1RC_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_0LD0RG_1RE0LF_0RB1RA_0RB1LC_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12803_05 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0LG_1LE0LB_1LF0RC_1RE1LA_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB0RG_1RE0RB_1RF0LC_1LE1RA_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_12803_06 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RD_0LE1RE_0RG0LF_0LG0RB_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LD_0RE1LE_0LG0RF_0RG0LB_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] [0;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12803_07 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0LD_1LA1RF_0LF0LF_0RG1LG_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12803_08 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0LD_1LE1RF_0LB0RC_0RE1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_12803_09 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1LF_0RE0LB_1LE1LC_0LA0LG_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_0LD1RF_0LE0RB_1RE1RC_0RA0RG_1RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D E F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_12803_10 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0LG_0LF1LB_0LC1RE_0RA---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD0RG_0RF1RB_0RC1LE_0LA---_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12803_11 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0LG_0RE1RE_0LC0RF_1LG0RG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD0RG_0LE1LE_0RC0LF_1RG0LG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_12803_12 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0LG_1LF1LB_0LC1RE_0RD---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD0RG_1RF1RB_0RC1LE_0LD---_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_12803_13 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LC_0RE0RG_1LF1RB_0LG0LA_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G B [1] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12803_14 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE1LB_0LB0RB_1RF1LG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE1RB_0RB0LB_1LF1RG_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
