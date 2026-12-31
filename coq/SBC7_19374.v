(* SBC7_19374.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19374) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19374_00 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LE0RD_1RC1LD_---1LF_1LG0LA_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RF_1RE0LD_1LC1RD_---1RF_1RG0RA_0LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19374_01 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LE0RD_1RC1LD_---1LF_1LG0LA_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RF_1RE0LD_1LC1RD_---1RF_1RG0RA_1LC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19374_02 : ~halts (TM_from_str "1RB1LB_1LC0LF_1RD0RA_1RF1RE_0RG0RD_0LA---_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19374_03 : ~halts (TM_from_str "1RB1LB_1LC0LF_1RE0RD_1LB1RE_1LF0RA_1RG0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RF_1LE0LD_1RB1LE_1RF0LA_1LG0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1101 d1a=111 *)
Lemma sbc7_19374_04 : ~halts (TM_from_str "1RB1LB_1LC0LG_---1LD_1RE1LA_1LD1RF_0RD0RE_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1;0;1] [1;1;0;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1101 d1a=111 *)
Lemma sbc7_19374_05 : ~halts (TM_from_str "1RB1LB_1LC0LG_---1LD_1RE1LA_1LD1RF_0RD0RE_1LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1;0;1] [1;1;0;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_19374_06 : ~halts (TM_from_str "1RB1LB_1LC0LG_---1LD_1RE1RF_0LC1RF_1RA0LA_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_---1RD_1LE1LF_0RC1LF_1LA0RA_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1;0;1;0] [1] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_19374_07 : ~halts (TM_from_str "1RB1LB_1LC0LG_---1LD_1RE1RF_1LD1RF_1RA0LA_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_---1RD_1LE1LF_1RD1LF_1LA0RA_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D C [1] [1] [1;0;1;0] [1] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19374_08 : ~halts (TM_from_str "1RB1LB_1LC0LG_0LD1LD_0LE0LC_0LF0RF_1RG---_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_0RD1RD_0RE0RC_0RF0LF_1LG---_0LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19374_09 : ~halts (TM_from_str "1RB1LB_1LC0LG_0LF0RD_0RE1RD_1LE1LB_0LA---_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_0RF0LD_0LE1LD_1RE1RB_0RA---_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19374_10 : ~halts (TM_from_str "1RB1LB_1LC0LG_0LF0RD_0RE1RD_1LE1LB_1RB---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_0RF0LD_0LE1LD_1RE1RB_1LB---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19374_11 : ~halts (TM_from_str "1RB1LB_1LC0LG_1LD0RD_0RE0LB_1RF1LE_1LA0RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_1RD0LD_0LE0RB_1LF1RE_1RA0LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19374_12 : ~halts (TM_from_str "1RB1LB_1LC0LG_1LF0RD_0RE1RD_1LE1LB_0RD---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_1RF0LD_0LE1LD_1RE1RB_0LD---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19374_13 : ~halts (TM_from_str "1RB1LB_1LC0LG_1RD0LD_0RC1LE_1LC0LF_1RA---_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_1LD0RD_0LC1RE_1RC0RF_1LA---_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19374_14 : ~halts (TM_from_str "1RB1LB_1LC0LG_1RE0RD_0LC1LB_1RG1RF_0RC0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
