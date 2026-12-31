(* SBC7_19893.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19893) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19893_00 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LE0LD_0LC0RE_0RA0LF_1RB0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RE0RD_0RC0LE_0LA0RF_1LB0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19893_01 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LE0LD_0LC0RE_0RA0LF_1RB0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RE0RD_0RC0LE_0LA0RF_1LB0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19893_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LE0LD_0LC0RG_0RA0LF_1RB0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RE0RD_0RC0LG_0LA0RF_1LB0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19893_03 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LE0LD_0LC1LG_0RA0LF_1RB0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RE0RD_0RC1RG_0LA0RF_1LB0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19893_04 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LE0LD_0LC1LG_0RA0LF_1RB1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RE0RD_0RC1RG_0LA0RF_1LB1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=00110 d1a=- *)
Lemma sbc7_19893_05 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LG0LD_1RE0LB_1RA0RD_---1RG_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [0] [1] [0;0;1;1;1] [0;0;1;1;0] [0;0;1;1;1] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19893_06 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RA1LD_1RE---_1RB1LA_0LB0LG_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1LA1RD_1LE---_1LB1RA_0RB0RG_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19893_07 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RB0LD_1LE0LD_1RA1RA_---0LG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1LB0RD_1RE0RD_1LA1LA_---0RG_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19893_08 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RB1LD_1RE---_1RB1LA_0LB0LG_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1LB1RD_1LE---_1LB1RA_0RB0RG_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19893_09 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RG0LD_1LA0RE_1LD0RA_0LC0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1LG0RD_1RA0LE_1RD0LA_0RC0RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F D [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19893_10 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RG0LD_1LA0RE_1LD0RA_0LC0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1LG0RD_1RA0LE_1RD0LA_0RC0RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F D [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19893_11 : ~halts (TM_from_str "1RB1LF_1LC0RF_---0LD_1LE0LB_1RA0LD_0RG1RG_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19893_12 : ~halts (TM_from_str "1RB1LF_1LC0RF_0LE0LD_1LB---_1LA1LB_1RG0LB_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LF_0RE0RD_1RB---_1RA1RB_1LG0RB_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D B [1] [0] [0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;0;1;0;1] [1] [1;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19893_13 : ~halts (TM_from_str "1RB1LF_1LC0RF_0RA0LD_1LE1LG_1LA0LF_0LC0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LF_0LA0RD_1RE1RG_1RA0RF_0RC0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19893_14 : ~halts (TM_from_str "1RB1LF_1LC0RF_0RA1LD_1LE0LG_0LB0LD_1RB1LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LF_0LA1RD_1RE0RG_0RB0RD_1LB1RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
