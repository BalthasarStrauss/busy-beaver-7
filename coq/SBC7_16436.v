(* SBC7_16436.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16436) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16436_00 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LE1LD_1RE---_1RB1LA_0LB0LG_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RE1RD_1LE---_1LB1RA_0RB0RG_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16436_01 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LE1LD_1RE---_1RB1LA_0LB0LG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RE1RD_1LE---_1LB1RA_0RB0RG_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16436_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LE1RD_0RA1LE_1RA0LC_0LE1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16436_03 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LG1LD_1LA0LE_1RB1LA_0LB0LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RG1RD_1RA0RE_1LB1RA_0RB0RD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16436_04 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LG1LD_1LA0LE_1RB1LA_0LB0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RG1RD_1RA0RE_1LB1RA_0RB0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16436_05 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LG1RD_1LB1LE_1LC1RA_---0LD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RG1LD_1RB1RE_1RC1LA_---0RD_1RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G D E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16436_06 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RA1LD_1LA0LE_1RB1LA_0LG0LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1LA1RD_1RA0RE_1LB1RA_0RG0RD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16436_07 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RB0LD_1LE0LD_1RA1RA_---0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1LB0RD_1RE0RD_1LA1LA_---0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16436_08 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RB1LD_1RE---_1RB1LA_0LB0LG_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1LB1RD_1LE---_1LB1RA_0RB0RG_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16436_09 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RD0LC_1LB0RE_1RA0LB_0RB1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16436_10 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RD0LC_1LD0RE_1RA0LB_0RB1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16436_11 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RE0LD_0LB1RB_0RA1RF_1RA0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_16436_12 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RE0LD_0RB1LD_1RG0LA_1RB1LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1LE0RD_0LB1RD_1LG0RA_1LB1RB_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16436_13 : ~halts (TM_from_str "1RB1LF_1LC0RF_0LA1RD_---1LE_0LA1RB_0LG0RE_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LF_0RA1LD_---1RE_0RA1LB_0RG0LE_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16436_14 : ~halts (TM_from_str "1RB1LF_1LC0RF_0LA1RD_---1LE_1LA1RB_0LG0RE_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LF_0RA1LD_---1RE_1RA1LB_0RG0LE_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
