(* SBC7_13099.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13099) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13099_00 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RG_0RE1LD_0LG0LF_1LE0LD_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13099_01 : ~halts (TM_from_str "1RB---_1RC0RF_0LD1RG_0LE1RD_1RA0RF_1LC1RC_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13099_02 : ~halts (TM_from_str "1RB---_1RC0RF_0LD1RG_0RB1RE_1LF0LD_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13099_03 : ~halts (TM_from_str "1RB---_1RC0RF_0LD1RG_1RE0RC_1LF1RC_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13099_04 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1RE_1RE0LF_1LD0RA_0RG1RC_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13099_05 : ~halts (TM_from_str "1RB---_1RC0RF_1LC1LD_1RB0LE_0LB0LG_1LE1RB_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RC1RD_1LB0RE_0RB0RG_1RE1LB_0LG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13099_06 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RG_1RE0LD_1LB0RA_0RE0LC_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13099_07 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RA_0LA1LE_0LC0RF_0RG0LC_1LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13099_08 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RD_0RB0LE_0LG1LF_1RC1RG_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13099_09 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_0LF0LE_1LF0RD_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13099_10 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_1RE0LD_1LB0RA_0RE0LC_0LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13099_11 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_1RF1LE_1RD0LC_1RC0RF_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13099_12 : ~halts (TM_from_str "1RB---_1RC0RG_0LC1LD_1RF0LE_0LB0RD_1RC0RA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RC1RD_1LF0RE_0RB0LD_1LC0LA_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13099_13 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0LB_1LD1LE_0LG0LF_1LE0LD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0LD0RB_1RD1RE_0RG0RF_1RE0RD_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13099_14 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RA_0LE0LF_1LE0LF_1LB0LF_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
