(* SBC7_12798.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12798) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12798_00 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_0RD1LE_0LF0LG_1RE0RA_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_0LD1RE_0RF0RG_1LE0LA_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_12798_01 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_1RE1RG_1RB0RA_0RE0LF_0RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12798_02 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LD_1RE0LA_0RB0LE_0RG0RG_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_12798_03 : ~halts (TM_from_str "1RB---_1LC1RF_1RD1LD_0LE0LB_0RA0RB_0RD0RG_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_12798_04 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LB1LA_0RF0LE_0RG0LF_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12798_05 : ~halts (TM_from_str "1RB---_1LC1RF_1RF0LD_1LE---_1RB0LG_0LG1LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1LF0RD_1RE---_1LB0RG_0RG1RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12798_06 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB0LC_1RD0LF_0RB0LD_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12798_07 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB0LD_1RF0LF_0RB1RC_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12798_08 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0RD_0RB0LE_0RB0LA_1RE0LE_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12798_09 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0RD_0RB0RE_0LB0LB_1RD1LF_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F C B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12798_10 : ~halts (TM_from_str "1RB---_1LC1RG_1LF0LD_0RE1RG_0LC0LB_1RB1LE_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RF0RD_0LE1LG_0RC0RB_1LB1RE_0LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12798_11 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_0LC1RB_1RF0LG_1RB0RE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_12798_12 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_1LB1LA_1RB0LF_0RG0LF_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_12798_13 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LC_1RC1RF_0LF1RA_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_12798_14 : ~halts (TM_from_str "1RB---_1RC0LB_1LD0RF_0LA0LE_1LG0LC_0LE1RA_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RB_1RD0LF_0RA0RE_1RG0RC_0RE1LA_1RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C E B [1] [0] [1;1;0] [0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.
