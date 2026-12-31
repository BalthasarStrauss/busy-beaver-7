(* SBC7_20245.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20245) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20245_00 : ~halts (TM_from_str "1RB1RE_1LC1LE_0LE1RD_0RF0LE_1RF1LC_0RA0LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_20245_01 : ~halts (TM_from_str "1RB1RE_1LC1LE_0LG0LD_1RA---_0RA0RF_0LB0RB_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E B [1] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20245_02 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LD1LC_1RE1LF_1RC0RA_0LC0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RD1RC_1LE1RF_1LC0LA_0RC0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20245_03 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LF0LD_0RE---_1LC0RA_1RG1LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_1RF0RD_0LE---_1RC0LA_1LG1RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_20245_04 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LC_1RE0LB_1LE0RA_1LG0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RC_1LE0RB_1RE0LA_1RG0RA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_20245_05 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LC_1RE0LB_1LE0RA_1LG1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RC_1LE0RB_1RE0LA_1RG1RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110101 d1=110111 d1a=11 *)
Lemma sbc7_20245_06 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LG0LD_1RE---_1RB0RG_0LB1LB_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1RG0RD_1LE---_1LB0LG_0RB1RB_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F B [0] [1] [0;1;0] [1] [1;1;0;1;0;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20245_07 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RA0LD_1LC0LF_0RF1RG_0RC1LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20245_08 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RA0LD_1LC0LF_1RB---_1LC1RG_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20245_09 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RA0LD_1LE0LF_0RF1RG_0RC1LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_20245_10 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RD0LB_1RG0RE_1RF---_0RC0RG_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F A [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20245_11 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE0LD_1LB0LC_1LE0RA_1LC1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE0RD_1RB0RC_1RE0LA_1RC1RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20245_12 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE0LD_1LB0LG_1LE0RA_1LC1LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE0RD_1RB0RG_1RE0LA_1RC1RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20245_13 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE0LD_1LB0RC_1LE0RA_1LC1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE0RD_1RB0LC_1RE0LA_1RC1RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20245_14 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE0LD_1LB0RG_1LE0RA_1LC1LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE0RD_1RB0LG_1RE0LA_1RC1RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
