(* SBC7_12805.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12805) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12805_00 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1RC_0LF0LE_1LF0RC_0LG0LE_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD1LC_0RF0RE_1RF0LC_0RG0RE_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_12805_01 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RC_0RA0LE_1LF0RF_1LC1RD_1LF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C F [1] [0] [0] [0] [0;1;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12805_02 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RF_1LB1LE_0RC0LC_0RA0LF_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_12805_03 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RG_1RB1LE_1RE0LF_1LC0RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12805_04 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LE_1LA1RC_1LC0RF_1LC0RG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_12805_05 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RF_1RC0LE_1LC0LD_1LG0RD_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LF_1LC0RE_1RC0RD_1RG0LD_0RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_12805_06 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1RC_1LE0RB_1RE0LF_1LB1LE_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12805_07 : ~halts (TM_from_str "1RB0LA_0LB0RC_1LD1RF_1LE0RG_1RB1RA_0RD0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12805_08 : ~halts (TM_from_str "1RB0LA_0LB0RC_1LD1RF_1LE0RG_1RB1RA_0RD1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12805_09 : ~halts (TM_from_str "1RB0LA_0LB0RC_1LD1RF_1LE0RG_1RB1RA_0RD1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_12805_10 : ~halts (TM_from_str "1RB0LA_0LB1LC_1RD0LE_---0RE_1RF0RC_1LA1RG_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1RC_1LD0RE_---0LE_1LF0LC_1RA1LG_0LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12805_11 : ~halts (TM_from_str "1RB0LA_0LC---_1RE0LD_1LC0LD_1RF0RF_1RG1LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12805_12 : ~halts (TM_from_str "1RB0LA_0LC0LE_0LD1LC_1RD1RE_0RA0RF_1RE0RG_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12805_13 : ~halts (TM_from_str "1RB0LA_0LC0RA_0RD1LB_0LE0RF_1RF---_0RG---_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12805_14 : ~halts (TM_from_str "1RB0LA_0LC0RA_1RD1LB_0RE---_1LG1RF_0RG1RA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
