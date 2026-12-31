(* SBC7_16488.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16488) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16488_00 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LF1LD_1LA---_0RF1RE_1RB0LG_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RF1RD_1RA---_0LF1LE_1LB0RG_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16488_01 : ~halts (TM_from_str "1RB1LG_0LC0RE_1RG0LD_1LE---_1RF0RA_1LC1RG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1LG0RD_1RE---_1LF0LA_1RC1LG_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16488_02 : ~halts (TM_from_str "1RB1LG_0LC0RF_0LA0RD_1LE---_0RF1RC_1LC1RE_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_0RA0LD_1RE---_0LF1LC_1RC1LE_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16488_03 : ~halts (TM_from_str "1RB1LG_0LC0RF_0RD0LC_0LE0RF_1LA0RC_1RE---_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16488_04 : ~halts (TM_from_str "1RB1LG_0LC0RF_0RD0LC_1LE0RG_1LA1LB_---1RC_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_16488_05 : ~halts (TM_from_str "1RB1LG_0LC0RF_0RD0LD_0LE---_1LA1RB_0RG1RA_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_0LD0RD_0RE---_1RA1LB_0LG1LA_1RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A C [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16488_06 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA0LD_0LE1RG_0RB0LC_1RC---_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16488_07 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA0LD_0LE1RG_0RB0LE_1RC---_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16488_08 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA0LD_0RE1RD_0RB0LC_1RC---_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16488_09 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA0LD_0RE1RD_0RB0LE_1RC---_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16488_10 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA0LD_0RE1RG_0RB0LC_1RC---_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16488_11 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA0LD_0RE1RG_0RB0LE_1RC---_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16488_12 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA0LD_1LE0RA_1LB0RD_1RC1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_1RA0RD_1RE0LA_1RB0LD_1LC1LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B D [1] [1] [0;0] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16488_13 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA0LD_1LE0RA_1RB1LB_1RC1LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_1RA0RD_1RE0LA_1LB1RB_1LC1RF_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16488_14 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA0LD_1LE0RE_0RB0LC_1RD---_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
