(* SBC7_13369.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13369) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13369_00 : ~halts (TM_from_str "1RB0LC_0LA0RC_1LD1RE_0LE0RA_0RF1RC_1LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13369_01 : ~halts (TM_from_str "1RB0LC_0LA0RC_1LD1RE_1LA0LB_0LF---_1RG0RF_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LC_1RD1LE_1RA0RB_0RF---_1LG0LF_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_13369_02 : ~halts (TM_from_str "1RB0LC_0LA0RC_1RD0LF_1RE0RG_1LA1RC_1LC1LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_13369_03 : ~halts (TM_from_str "1RB0LC_0LA0RC_1RD1LG_1RE---_1RF0RF_1RA1RE_1LB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13369_04 : ~halts (TM_from_str "1RB0LC_0LA0RD_0LD1RG_1RE0RG_1RF0LE_1RB---_1LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13369_05 : ~halts (TM_from_str "1RB0LC_0LA0RD_0RD1LA_0RE1LF_1LD1RE_0LG1RC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LD_0LD1RA_0LE1RF_1RD1LE_0RG1LC_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13369_06 : ~halts (TM_from_str "1RB0LC_0LA0RD_0RD1LE_1RA1RF_1LA0LA_0RG---_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_13369_07 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LC_1RE0RG_1LA0RF_1RD0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_13369_08 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LC_1RE0RG_1LC0RF_1RD0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13369_09 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LC_1RE1LG_1LC0RF_1RD0LB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13369_10 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LG_1RE1LF_1LA0RF_1RD0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13369_11 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0RB_1RE1LC_1LA0RF_1RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13369_12 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0RB_1RE1LG_1LA0RF_1RD1RB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13369_13 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0RG_1LE1RF_0LF---_0RC0LG_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13369_14 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1LF_1RE---_0RF0LG_1LG0RD_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [0;1] [0] [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.
