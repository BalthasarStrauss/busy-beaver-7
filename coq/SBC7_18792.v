(* SBC7_18792.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18792) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_18792_00 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LF0LD_1RE1RA_0RB---_1RG0LA_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18792_01 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LF0RD_---0LE_0RB0RG_1RE0LA_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18792_02 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LF0RD_---0RE_0LB0RG_1RG0LA_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18792_03 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LF0RD_0LA0RE_0RB---_1RG1RD_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18792_04 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LF0RD_0RE0LE_0RB---_1RG0LA_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18792_05 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LF0RD_0RG0LE_0RB0LC_1RE0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18792_06 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RD0LD_0LE0RF_1LA0LF_1RC0RA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18792_07 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RD0LD_0LE0RF_1LA1RE_1RC0RA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18792_08 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RE1LD_0LB1LG_1LD0RA_0RE0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18792_09 : ~halts (TM_from_str "1RB0LG_1LC1RG_1RD0LB_1RF0RE_0LC1RF_0RA0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18792_10 : ~halts (TM_from_str "1RB0LG_1LC1RG_1RD0LB_1RF1RE_1RF0LF_0RA0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18792_11 : ~halts (TM_from_str "1RB0LG_1RC---_0LD1RF_1LE1RD_1RC0LD_1RG1RA_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18792_12 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0LA_1LE0RE_0LF0RG_1RC1LD_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0LD0RA_1RE0LE_0RF0LG_1LC1RD_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18792_13 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0LB_1RE1LF_0RF0LA_1LG0RG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0LD0RB_1LE1RF_0LF0RA_1RG0LG_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_18792_14 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RB_1LE0RA_0LF0LA_1RB0LA_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.
