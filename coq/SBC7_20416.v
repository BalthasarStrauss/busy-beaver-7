(* SBC7_20416.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20416) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20416_00 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RE_0RA0LE_1RB1LF_0RF0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20416_01 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RE_1RA0LE_1RB1LF_0RF0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1 *)
Lemma sbc7_20416_02 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RF_---0LE_0LG1LF_1LA0LF_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20416_03 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD1RF_1RB1LE_0LC1LF_0RA0RD_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20416_04 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD1RF_1RB1LE_1RD0LC_0LA0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20416_05 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD1RF_1RB1LE_1RD0LC_1LA0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20416_06 : ~halts (TM_from_str "1RB1RG_1RC0RB_1RD0RF_0RE0LG_1RF1RC_1LA---_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20416_07 : ~halts (TM_from_str "1RB1RG_1RC0RB_1RD0RG_0RE0LG_1RF1RC_0LA---_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20416_08 : ~halts (TM_from_str "1RB1RG_1RC0RB_1RD0RG_0RE0LG_1RF1RC_1LA---_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20416_09 : ~halts (TM_from_str "1RB1RG_1RC0RB_1RD0RG_0RE0LG_1RF1RC_1LD---_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20416_10 : ~halts (TM_from_str "1RB1RG_1RC0RB_1RD0RG_0RE0LG_1RF1RC_1RG---_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_20416_11 : ~halts (TM_from_str "1RB1RG_1RC0RB_1RD1RF_1LE0LD_0LA1LD_0LB0RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20416_12 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD0RA_1LE0LD_0LA0LF_0LC0LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD0LA_1RE0RD_0RA0RF_0RC0RE_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20416_13 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD1RE_0LA1LD_0RF0RB_0RG0LF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20416_14 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD1RG_1RE0LF_0LD---_0LA1LF_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
