(* SBC7_14336.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14336) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14336_00 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RD_0LE1RF_1RB1LC_0LC0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LD_0RE1LF_1LB1RC_0RC0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14336_01 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RD_0LE1RF_1RB1LC_0LG0LA_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LD_0RE1LF_1LB1RC_0RG0RA_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_14336_02 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RE_0LE1LD_0LG0RF_0RD1LG_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LE_0RE1RD_0RG0LF_0LD1RG_1LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D C [0] [1] [0;1;1] [1] [1;1;1;0;0;1] [1;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=110111 d1a=11 *)
Lemma sbc7_14336_03 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RE_1LC1LF_1RD0RD_0LA1LC_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LE_1RC1RF_1LD0LD_0RA1RC_1RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [0;1] [1] [1;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;1;0;1] [1;1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14336_04 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RF_0LE0RA_1RB1LC_0LE1LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LF_0RE0LA_1LB1RC_0RE1RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14336_05 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RF_0LE1LB_0RF1LC_0LA1RG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LF_0RE1RB_0LF1RC_0RA1LG_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14336_06 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RF_0LE1LB_1RB1LC_0LA1RG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LF_0RE1RB_1LB1RC_0RA1LG_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14336_07 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RF_0LE1LB_1RB1LC_0LE1RG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LF_0RE1RB_1LB1RC_0RE1LG_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14336_08 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RF_0LE1RA_1RB1LC_0LE1LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LF_0RE1LA_1LB1RC_0RE1RB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001001 d1=001011 d1a=- *)
Lemma sbc7_14336_09 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RF_1LE0LD_0LA1RD_1RC0RA_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LF_1RE0RD_0RA1LD_1LC0LA_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [0;0;1;0;0;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_14336_10 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RF_1LE1RA_0LA0LD_1LD1RC_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LF_1RE1LA_0RA0RD_1RD1LC_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B E [1] [0] [0;1;0] [0] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14336_11 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RG_0LE1RF_0RF1LC_1LE0LA_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LG_0RE1LF_0LF1RC_1RE0RA_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_14336_12 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RG_1LE1RE_0LA0LF_1LE0RA_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LG_1RE1LE_0RA0RF_1RE0LA_1RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14336_13 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1LE_1RE0LA_1RC0RF_1LG0RD_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1RE_1LE0RA_1LC0LF_1RG0LD_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14336_14 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1LG_0LE1RA_0RF1LC_0LA0RF_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1RG_0RE1LA_0LF1RC_0RA0LF_0LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
