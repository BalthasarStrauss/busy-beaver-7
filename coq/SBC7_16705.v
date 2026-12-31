(* SBC7_16705.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16705) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16705_00 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_1LF0RF_1RE1RC_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16705_01 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LE_1LD1RA_0RA1LF_0LG1RC_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16705_02 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LG_1LE0RG_0LF1LG_1RG1RD_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F D A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16705_03 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LG_1LE0RG_0LF1LG_1RG1RD_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16705_04 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LG_1LE0RG_1LF0RA_1RE1LG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16705_05 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LG_1LE0RG_1LF0RA_1RE1LG_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16705_06 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LG_1LE0RG_1LF0RF_1RE1LG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16705_07 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LG_1LE0RG_1LF0RF_1RE1LG_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16705_08 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0RG_1RE0LF_0LD1RG_1LD1RF_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16705_09 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1LE_1LB0RG_0LF1RF_1RG0LC_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16705_10 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1LE_1LB0RG_0LF1RG_1RG1LE_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16705_11 : ~halts (TM_from_str "1RB1RC_0RC---_1LC1RD_0RE0LD_1LF0RG_0LA0RA_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16705_12 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RD_0LA1RE_0RC0LF_0LA1LG_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1RD0LD_0RA1LE_0LC0RF_0RA1RG_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16705_13 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1LE_0LA0RE_0RF0LC_0LD1RG_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16705_14 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1LF_0LA1RE_0RG0LF_0RD1LD_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
