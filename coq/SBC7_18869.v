(* SBC7_18869.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18869) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18869_00 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD0LE_0LC---_0LF1LE_1RF1RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18869_01 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD0LE_0LC1RF_1LC1RE_1RG---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_18869_02 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD0LE_1LC0RA_0LF---_1LD1LG_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LG_1LD0RE_1RC0LA_0RF---_1RD1RG_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G A [1] [1] [0] [1] [0;0;0;0] [0;0;1;0] [0;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_18869_03 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD0RE_0LE1LC_1RA0LF_1LD0RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D B E [1] [0] [0;1] [0] [1;0;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18869_04 : ~halts (TM_from_str "1RB0RB_1LA0LC_0LD0LG_1RE1LF_0RF0LB_1LC0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RA0RC_0RD0RG_1LE1RF_0LF0RB_1RC0LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18869_05 : ~halts (TM_from_str "1RB0RB_1LA0RC_0RD0RG_1LE1RF_0LF0RB_1RC0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18869_06 : ~halts (TM_from_str "1RB0RB_1LA0RC_1LD1RE_0LE---_0RF0LG_1LA1RF_0LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18869_07 : ~halts (TM_from_str "1RB0RB_1LA0RC_1LD1RE_0LE---_0RF0LG_1LA1RF_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18869_08 : ~halts (TM_from_str "1RB0RB_1LB0RC_1LF1RD_0RE0LG_1LA1RE_0LD---_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18869_09 : ~halts (TM_from_str "1RB0RB_1LC---_1RD0LD_0LE0RG_0RF0LB_1RG0LE_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC---_1LD0RD_0RE0LG_0LF0RB_1LG0RE_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18869_10 : ~halts (TM_from_str "1RB0RB_1LC0LG_1RF0RD_1RB1LE_0LF0RC_1RA0LD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_18869_11 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LE0LD_1RA---_0RF1RG_0RB1RE_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C E [0] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_18869_12 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LE1LD_1RB---_0RF1RG_0RB1RE_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C E [0] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18869_13 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LF1RD_0RG0LE_0RA1LF_0LD---_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18869_14 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LF1RD_0RG0LE_0RC1LF_0LD---_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
