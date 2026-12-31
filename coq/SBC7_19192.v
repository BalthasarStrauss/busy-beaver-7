(* SBC7_19192.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19192) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_19192_00 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LD1LF_0LE0LD_1RF1LC_0RA---_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RG_1RD1RF_0RE0RD_1LF1RC_0LA---_0RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19192_01 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LD1RE_0LE0RA_1RF0LB_0RC1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19192_02 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LD1RE_0LE0RA_1RG1RF_0LB---_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19192_03 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1LC_1RE0LE_0RF1LB_1LB1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19192_04 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1LC_1RE0LE_0RF1LB_1LC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19192_05 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1RA_0LE---_1LF1RE_1RC0LE_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19192_06 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1RA_1LE---_1RC0LF_0RC1RD_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19192_07 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1RA_1LE---_1RC0LF_0RC1RD_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19192_08 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1RA_1LE---_1RC0LF_1LE1RD_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19192_09 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1RA_1LE---_1RC0LF_1LE1RF_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19192_10 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1RF_1LE1RD_1RC0LD_1RB---_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19192_11 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1RF_1LE1RD_1RC0LD_1RB---_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19192_12 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1RF_1RC0LE_1LD1RE_1RB---_0LB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19192_13 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1RF_1RC0LE_1LD1RE_1RB---_0LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19192_14 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LC0LD_1RB1LE_1LF0LD_1LD1LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1RC0RD_1LB1RE_1RF0RD_1RD1RA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
