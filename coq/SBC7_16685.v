(* SBC7_16685.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16685) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16685_00 : ~halts (TM_from_str "1RB1RC_0LC0LA_0RD0LC_1LE1RF_1LA0RG_0RE1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16685_01 : ~halts (TM_from_str "1RB1RC_0LC0LA_0RF1RD_0LE---_0RG0LC_1LD1RE_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16685_02 : ~halts (TM_from_str "1RB1RC_0LC0LA_1RD0LD_0RE0LF_1LB1RC_0RA0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16685_03 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_0LB0LG_0RF0RE_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_16685_04 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_0LB0LG_1RF---_0RA0RE_1RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [1] [0;1;0] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_16685_05 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_0LB0LG_1RF---_0RA0RE_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [1] [0;1;0] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16685_06 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_1LB1RG_1RF1LA_1RD1LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16685_07 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_1LB1RG_1RF1LD_1RD1LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16685_08 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_1RA1LA_0RD0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16685_09 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RE1LD_1RA1LA_0RD0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16685_10 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RD0LD_0RE0LF_1LB1LF_0RA0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16685_11 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RD1RC_1LE0RA_1LG1LF_---0RB_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16685_12 : ~halts (TM_from_str "1RB1RC_0LC0LE_0LB0RD_1LE---_0LF0RF_1RA1LG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RE_0RB0LD_1RE---_0RF0LF_1LA1RG_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_16685_13 : ~halts (TM_from_str "1RB1RC_0LC0LE_0RG1LD_0LE---_0RA1LF_0LB0LG_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RE_0LG1RD_0RE---_0LA1RF_0RB0RG_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B E [0] [0] [1;0] [0] [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_16685_14 : ~halts (TM_from_str "1RB1RC_0LC0LE_1RD1LB_0RA0RE_0RF0LD_0RG1LD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.
