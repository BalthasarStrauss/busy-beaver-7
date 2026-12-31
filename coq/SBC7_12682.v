(* SBC7_12682.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12682) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_12682_00 : ~halts (TM_from_str "1RB---_1RC1RD_0LB1RC_1RE1RA_1LF0RB_1RF0LG_1LB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12682_01 : ~halts (TM_from_str "1RB---_1RC1RD_1LB1RE_1RA1LE_0RG0LF_0LD1RF_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12682_02 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0LF_0LC0RE_0LB1LF_0LG0RA_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RD0RF_0RC0LE_0RB1RF_0RG0LA_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12682_03 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RD_0RG1LE_0LC1RF_0LD0LE_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12682_04 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RG_0LF0LE_1LD0LD_1RF0RC_1RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12682_05 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1LD_1RE1LD_1RA0LF_0RA0RG_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12682_06 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1LE_1RB0LC_0RD1RG_1RE0RA_0LF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12682_07 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RB_1LD0LE_0LF1RD_1RA0RC_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_12682_08 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RG_1RB1LE_0LF0LF_1LC0RA_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_12682_09 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RA_1RC0RE_0LC0LF_1LE0RF_1RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LA_1LC0LE_0RC0RF_1RE0LF_1LE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D E [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_12682_10 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RF_1RC0LE_1LC0LD_1LA0RB_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LF_1LC0RE_1RC0RD_1RA0LB_0RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12682_11 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LE_0LC0RF_1RF1LE_1RA0LG_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_12682_12 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1RC_1LE0RB_1RE0LF_1LB1LE_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12682_13 : ~halts (TM_from_str "1RB0LA_0LB0RC_1LD1RF_1LE0RG_1RB1RA_0RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12682_14 : ~halts (TM_from_str "1RB0LA_0LC---_0LD1LC_1RD1RE_0RA0RF_1RG0RG_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
