(* SBC7_14535.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14535) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14535_00 : ~halts (TM_from_str "1RB0RB_0LC0LC_1RD1LD_0RE0LG_0RF0LE_1RA0RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14535_01 : ~halts (TM_from_str "1RB0RB_0LC0LD_1LE1RD_0RE0LF_1LF0RF_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RD_1RE1LD_0LE0RF_1RF0LF_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14535_02 : ~halts (TM_from_str "1RB0RB_0LC0LD_1LE1RD_0RE0LG_1LF0RF_0LA1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RD_1RE1LD_0LE0RG_1RF0LF_0RA1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_14535_03 : ~halts (TM_from_str "1RB0RB_0LC0LD_1RE0LD_1LB0RE_1RF1RB_0RD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B G [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14535_04 : ~halts (TM_from_str "1RB0RB_0LC0LE_1RD1LD_0RE0LF_0RG1RF_0LB---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14535_05 : ~halts (TM_from_str "1RB0RB_0LC0LF_0RE1LD_1LE1LG_1RA0LA_0RC1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RF_0LE1RD_1RE1RG_1LA0RA_0LC1RE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14535_06 : ~halts (TM_from_str "1RB0RB_0LC0LF_1LD0RC_0LE0RG_1RA0LA_---0RG_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14535_07 : ~halts (TM_from_str "1RB0RB_0LC0LF_1LE1RD_0RE0LB_1LF0RF_0LA1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RF_1RE1LD_0LE0RB_1RF0LF_0RA1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14535_08 : ~halts (TM_from_str "1RB0RB_0LC0LF_1LF1RD_0RE---_1LF1RA_0LA0RG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14535_09 : ~halts (TM_from_str "1RB0RB_0LC0LF_1LF1RD_0RE---_1LF1RA_0LA0RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14535_10 : ~halts (TM_from_str "1RB0RB_0LC0LF_1RF1LD_1LE1RF_0LC0LB_0RD1LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RF_1LF1RD_1RE1LF_0RC0RB_0LD1RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14535_11 : ~halts (TM_from_str "1RB0RB_0LC0LF_1RG1LD_1LE1LG_0RF0LB_0RC1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RF_1LG1RD_1RE1RG_0LF0RB_0LC1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14535_12 : ~halts (TM_from_str "1RB0RB_0LC0LG_0LA1LD_1RE0RG_1RB0RF_1RD---_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14535_13 : ~halts (TM_from_str "1RB0RB_0LC0LG_1LD0RD_1RE---_0RF1RE_1LF1LB_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1RD0LD_1LE---_0LF1LE_1RF1RB_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E B A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14535_14 : ~halts (TM_from_str "1RB0RB_0LC0LG_1LE0RD_1RC1LD_0RC1LF_1LB---_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1RE0LD_1LC1RD_0LC1RF_1RB---_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
