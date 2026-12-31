(* SBC7_17403.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17403) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17403_00 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RB_0LE0RG_0RF1LF_1RE0LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LB_0RE0LG_0LF1RF_1LE0RA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17403_01 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1LD_1LE1LE_1LA0LF_1LC---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD1RD_1RE1RE_1RA0RF_1RC---_1LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17403_02 : ~halts (TM_from_str "1RB0LD_0RC1LC_1LD1RE_1LB1LG_0RG0LF_---1RB_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RC_1RD1LE_1RB1RG_0LG0RF_---1LB_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17403_03 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD1RF_1LB1LE_0LA0LG_0RA0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_0RD1LF_1RB1RE_0RA0RG_0LA0RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17403_04 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD1RF_1LB0RA_0LF0LG_1RA0LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD1LF_1RB0LA_0RF0RG_1LA0RB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17403_05 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD1RG_1LB---_0LF0LA_0RA0LB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD1LG_1RB---_0RF0RA_0LA0RB_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17403_06 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD1RG_1LB---_0LF0LA_1RE0LB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD1LG_1RB---_0RF0RA_1LE0RB_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17403_07 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RB_0LE0RF_0RG1LF_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LB_0RE0LF_0LG1RF_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17403_08 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1LG_1LE1LF_1RG1LF_0LE0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1RG_1RE1RF_1LG1RF_0RE0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17403_09 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE1RB_0RA1LF_0LA0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE1LB_0LA1RF_0RA0RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17403_10 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE1RB_1RG1LF_0LA0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE1LB_1LG1RF_0RA0RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17403_11 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0LE_0LE0LG_0RA1LF_0LA0LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0RE_0RE0RG_0LA1RF_0RA0RD_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17403_12 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RA_1RB0LE_1LF0LG_0LD1LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LA_1LB0RE_1RF0RG_0RD1RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17403_13 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD0LG_0LE0LA_1RF1LE_1RG1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD0RG_0RE0RA_1LF1RE_1LG1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_17403_14 : ~halts (TM_from_str "1RB0LD_1LB0LC_1LD0LG_1LE0RE_0RF0RC_0RG1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB0RC_1RD0RG_1RE0LE_0LF0LC_0LG1LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E A [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [0;0;0;1;0] 15000%N. Qed.
