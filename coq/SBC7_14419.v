(* SBC7_14419.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14419) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_14419_00 : ~halts (TM_from_str "1RB0LG_1LC1RD_---0LD_0RE1LE_0LF0RA_1RA1LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_14419_01 : ~halts (TM_from_str "1RB0LG_1LC1RD_---0LD_0RE1LE_0LF0RA_1RA1LG_1LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14419_02 : ~halts (TM_from_str "1RB0LG_1LC1RD_---0LD_1LE1LF_1RB1RC_0LA0RG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LD_---0RD_1RE1RF_1LB1LC_0RA0LG_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14419_03 : ~halts (TM_from_str "1RB0LG_1LC1RD_---0LD_1LE1LF_1RB1RC_0LA0RG_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LD_---0RD_1RE1RF_1LB1LC_0RA0LG_1RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14419_04 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LB1LD_0RE1RA_0RB0LF_1LA---_1RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14419_05 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LE0LD_1RC0RG_1RF1LC_0RA0LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A B [0] [0] [1;0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14419_06 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LF0LD_0LE---_1LC0RG_1RF0RE_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14419_07 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LF0LD_1RA0LE_0RB1LC_0RA1LC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14419_08 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RA0LD_0LE---_1LF0RC_1RB0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LD_0LA0RD_0RE---_1RF0LC_1LB0RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14419_09 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RA0LD_0LE---_1LF0RF_0RG0LB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LD_0LA0RD_0RE---_1RF0LF_0LG0RB_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14419_10 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RA0LD_1RE0RG_0LF0LD_1RC1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A B [0] [0] [1;0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14419_11 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RD0LD_0RE0LA_0LF0RG_1RG---_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14419_12 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RD0LD_1RE0LA_0LE1RF_0RB---_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14419_13 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RD0LD_1RE0LA_0LE1RF_0RB---_1RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14419_14 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RE0RD_1RC1RE_1RF0LC_0LA---_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
