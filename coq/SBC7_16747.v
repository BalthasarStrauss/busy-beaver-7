(* SBC7_16747.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16747) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16747_00 : ~halts (TM_from_str "1RB1RC_0RC1RF_0RD0LC_1LE0RF_1LA0RA_1LG1LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16747_01 : ~halts (TM_from_str "1RB1RC_0RC1RF_0RD0LC_1LE0RG_1LA0RA_---1LE_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16747_02 : ~halts (TM_from_str "1RB1RC_0RC1RF_0RD0LC_1LE0RG_1LA0RA_---1LE_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16747_03 : ~halts (TM_from_str "1RB1RC_0RC1RF_0RD0LC_1LE0RG_1LA0RA_---1LE_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16747_04 : ~halts (TM_from_str "1RB1RC_0RC1RF_0RD0LC_1LE0RG_1LA0RA_---1LE_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16747_05 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LC1RD_0RE0LD_1LF0RB_0LA0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16747_06 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LC1RD_1LA0LE_1RG1LD_0RA0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_16747_07 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD1LF_0LA0LE_1LA---_1LB0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD1RF_0RA0RE_1RA---_1RB0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16747_08 : ~halts (TM_from_str "1RB1RC_0RC1RG_0LD0RE_1RE0LE_0RF1RG_1LC1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16747_09 : ~halts (TM_from_str "1RB1RC_0RC1RG_0LD0RE_1RE1RF_0RF0LF_1LC1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_16747_10 : ~halts (TM_from_str "1RB1RC_0RC1RG_0RD0RE_1LE0RA_1LF---_0LG1RF_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G B D [0] [1] [1;0] [1] [0;0;1;1;1;1] [1;0;1;1;1;1] [1;0;1;0;1;0] [1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16747_11 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD0RF_0LA0RE_0RB0LC_1LA---_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16747_12 : ~halts (TM_from_str "1RB1RC_1LA---_0LF0RD_1LE1RG_0LA0RF_0RD0LF_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16747_13 : ~halts (TM_from_str "1RB1RC_1LA---_0RD0LC_1LE1RG_0LF0RC_1RC1RB_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16747_14 : ~halts (TM_from_str "1RB1RC_1LA---_0RE0RD_1RC0RA_1RF0LG_0LE1RD_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
