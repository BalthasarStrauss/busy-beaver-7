(* SBC7_13173.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13173) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13173_00 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LA0LD_1RE1RC_0RF1LG_0LA1RD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13173_01 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RC0LD_1RE1RF_0RF---_0LA1RG_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13173_02 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LB0LD_1LA0LF_0RB0LF_0RD0LG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1RB0RD_1RA0RF_0LB0RF_0LD0RG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13173_03 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RE0LD_0RB0LA_0RG0LF_---1RE_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13173_04 : ~halts (TM_from_str "1RB0LA_1LC0RF_---0RD_0RF0LE_1LA0RG_1RE0LC_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_13173_05 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LF1LD_0LE0LG_0RB---_1RA0RC_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_0RF1RD_0RE0RG_0LB---_1LA0LC_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [1] [1;0;1] [1] [1;1;0;1;0;1] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13173_06 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RE0LD_0RB0LA_1RF0LE_0RG---_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13173_07 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RE0RD_0RE0LE_1LA0RF_1RC1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13173_08 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RE0LD_0RB0LA_1RA0RF_1RC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13173_09 : ~halts (TM_from_str "1RB0LA_1LC1LF_1RF0LD_0RE0LA_0LC0RF_1RB0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_13173_10 : ~halts (TM_from_str "1RB0LA_1LC1RE_0LA0LD_0LE0LE_1RF1RG_1RD0RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13173_11 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_---0RB_0RF0LB_1RG0RD_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13173_12 : ~halts (TM_from_str "1RB0LA_1LC1RF_---1LD_1RE0LA_1LA0RB_1RB0RG_0LG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13173_13 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RE_1LF0LE_0RG1LF_1RG1RA_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13173_14 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RF_1RC0LE_0RC1LF_1RG0LA_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
