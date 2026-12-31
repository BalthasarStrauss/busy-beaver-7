(* SBC7_19212.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19212) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19212_00 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD0RF_0LE1LA_1RB1LC_0LA0RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LG_1RD0LF_0RE1RA_1LB1RC_0RA0LD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19212_01 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD0RF_0LE1LA_1RB1LC_0LE0RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LG_1RD0LF_0RE1RA_1LB1RC_0RE0LD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_19212_02 : ~halts (TM_from_str "1RB0RG_0RC1RG_1RD0LE_1LC0RA_0LF---_1LD1LG_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LG_1LD0RE_1RC0LA_0RF---_1RD1RG_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G A [1] [1] [0] [1] [0;0;0;0] [0;0;1;0] [0;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19212_03 : ~halts (TM_from_str "1RB0RG_1LB0LC_0LD---_1LE1RF_0LF0RA_1RG0LG_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19212_04 : ~halts (TM_from_str "1RB0RG_1LB0LC_0LD1LC_1RE1RA_1RF---_1LC1RA_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19212_05 : ~halts (TM_from_str "1RB0RG_1LB0LC_0LD1LC_1RE1RA_1RF---_1RA1RA_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19212_06 : ~halts (TM_from_str "1RB0RG_1LB0LC_0LD1LC_1RE1RF_1RF---_1RB1RA_1RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19212_07 : ~halts (TM_from_str "1RB0RG_1LB0LC_1LD1RF_1LE0LE_0LF0RC_0RA0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB0RC_1RD1LF_1RE0RE_0RF0LC_0LA0RC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19212_08 : ~halts (TM_from_str "1RB0RG_1LB0LC_1RD0LF_0LE1RG_---1RA_1LC1RF_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19212_09 : ~halts (TM_from_str "1RB0RG_1LB0LC_1RD0LF_0RE0LA_0LB1RF_1RD1RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19212_10 : ~halts (TM_from_str "1RB0RG_1LB1LC_0LD0LF_1LE1RA_0RD---_0LA0RD_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_0RD0RF_1RE1LA_0LD---_0RA0LD_1RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_19212_11 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RF1LD_0LF0LE_1RD1RC_0RA0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G C [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_19212_12 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RF1LD_0LF0LE_1RD1RC_0RA0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G C [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19212_13 : ~halts (TM_from_str "1RB0RG_1LC---_0LD0LB_1LE1RF_0LF0RA_1RG0LG_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19212_14 : ~halts (TM_from_str "1RB0RG_1LC---_0LD0LD_1RE0LA_0RF1LA_0LA1RD_0LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
