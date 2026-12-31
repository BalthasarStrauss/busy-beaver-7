(* SBC7_18807.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18807) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0001 d1a=001 *)
Lemma sbc7_18807_00 : ~halts (TM_from_str "1RB0RA_0RC0RB_1LD1RG_1LE0LB_1RA0LF_1LG---_0LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B C [0] [1] [1;1] [1] [0;0;1;1] [0;0;0;1] [1;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18807_01 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD0RA_0LE0LG_1RB0LF_1LC1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LC_1RD0LA_0RE0RG_1LB0RF_1RC1RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18807_02 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD0RG_1LE---_1RA1LF_1LB0LD_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_18807_03 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LD0RA_1LE0RA_1LG0LF_0LE---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LD_1RD0LA_1RE0LA_1RG0RF_0RE---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18807_04 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD1LD_1LE---_1RA0LF_1RA1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18807_05 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD0LB_1LE0LE_1RA0LC_1RE0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18807_06 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD0LB_1LE0LF_1RA0LD_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18807_07 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD0LB_1LE1RB_1RA0LC_1RE0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18807_08 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD0LG_1LE0LE_1RA0LC_0RE0RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18807_09 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD0LG_1LE0LE_1RA0LC_1RE0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18807_10 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1RD_0LE0LE_0RF1LC_0LG1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18807_11 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1RD_0LE0LE_1RA1LC_1LB1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18807_12 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1RD_0LE0LE_1RA1LC_1LC1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18807_13 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1RD_0LE0LE_1RA1LC_1RG1RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18807_14 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1RD_0LE0LE_1RA1LC_1RG1RE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.
