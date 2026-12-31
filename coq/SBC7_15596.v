(* SBC7_15596.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15596) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15596_00 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD1LG_0RE1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD1RG_0LE1LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15596_01 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD1LG_0RE1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD1RG_0LE1LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15596_02 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD1LG_0RE1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD1RG_0LE1LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15596_03 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD1LG_0RE1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD1RG_0LE1LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15596_04 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1RE1LG_0LC0RB_0RD1RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1LE1RG_0RC0LB_0LD1LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15596_05 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0RE_1LE0RB_1RD1LG_0RE1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0LE_1RE0LB_1LD1RG_0LE1LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15596_06 : ~halts (TM_from_str "1RB1LC_1LA0LG_0LD0RB_1RE1LF_0RF---_1LC0RC_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RG_0RD0LB_1LE1RF_0LF---_1RC0LC_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15596_07 : ~halts (TM_from_str "1RB1LC_1LA0LG_0LD1RE_1RE1LF_0RF0LB_1LC0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RG_0RD1LE_1LE1RF_0LF0RB_1RC0LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15596_08 : ~halts (TM_from_str "1RB1LC_1LA0LG_0RD---_1RF0RE_1LG1RD_1LF1LB_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RG_0LD---_1LF0LE_1RG1LD_1RF1RB_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15596_09 : ~halts (TM_from_str "1RB1LC_1LA0LG_1LD0LA_1LE0RB_1LF1RD_0RE---_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RG_1RD0RA_1RE0LB_1RF1LD_0LE---_0LE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15596_10 : ~halts (TM_from_str "1RB1LC_1LA0LG_1LD0RB_1RE0RA_1LD1RF_1RA0RE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15596_11 : ~halts (TM_from_str "1RB1LC_1LA0LG_1LD0RD_0LE1RF_1RF1LC_0RC0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RG_1RD0LD_0RE1LF_1LF1RC_0LC0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=11 d1=10 d1a=- *)
Lemma sbc7_15596_12 : ~halts (TM_from_str "1RB1LC_1LA0RA_0LD---_1LE1RF_0LB1LG_1RD0LE_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_0RD---_1RE1LF_0RB1RG_1LD0RE_0LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D E G [1] [1] [1] [1] [1;1] [1;0] [1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15596_13 : ~halts (TM_from_str "1RB1LC_1LA0RA_0RD---_1LE1RD_0LB0LF_1LE1RG_1LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_0LD---_1RE1LD_0RB0RF_1RE1LG_1RG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=11 d1=10 d1a=- *)
Lemma sbc7_15596_14 : ~halts (TM_from_str "1RB1LC_1LA0RA_0RD---_1RF0LE_1RD1LG_1LE1RD_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_0LD---_1LF0RE_1LD1RG_1RE1LD_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [1] [1] [1] [1] [1;1] [1;0] [1;1] (@nil Sym) [1;1] 15000%N. Qed.
