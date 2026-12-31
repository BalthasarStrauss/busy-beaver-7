(* SBC7_16477.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16477) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16477_00 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD1RD_0RB0LE_1LA0LF_1RA1RC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_16477_01 : ~halts (TM_from_str "1RB1LG_0LB0LC_0LD1RE_1LA1RB_0RF---_0RG0RD_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0RC_0RD1LE_1RA1LB_0LF---_0LG0LD_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16477_02 : ~halts (TM_from_str "1RB1LG_0LB0LC_1RD1LE_0RE0LA_1LF0RF_0LC1RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0RC_1LD1RE_0LE0RA_1RF0LF_0RC1LD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16477_03 : ~halts (TM_from_str "1RB1LG_0LB0RC_0LD0RA_1RE1LF_1LE1LD_1LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0LC_0RD0LA_1LE1RF_1RE1RD_1RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_16477_04 : ~halts (TM_from_str "1RB1LG_0LB0RC_0RD---_1RE1RA_0LF0LA_1LA1LE_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0LC_0LD---_1LE1LA_0RF0RA_1RA1RE_0RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B F A [1] [0] [1;0;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16477_05 : ~halts (TM_from_str "1RB1LG_0LB0RC_1LD1RE_0LE---_0RF1LF_1LA0RG_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16477_06 : ~halts (TM_from_str "1RB1LG_0LB0RC_1LD1RE_0LE0RB_0RF0LA_1LA1RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16477_07 : ~halts (TM_from_str "1RB1LG_0LB0RC_1RD0LF_0RE---_1LF0RG_0LA0RF_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0LC_1LD0RF_0LE---_1RF0LG_0RA0LF_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_16477_08 : ~halts (TM_from_str "1RB1LG_0LB0RC_1RD1LG_0LE0RF_1LC0LE_1RA---_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0LC_1LD1RG_0RE0LF_1RC0RE_1LA---_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16477_09 : ~halts (TM_from_str "1RB1LG_0LB1LC_1LD0LG_1RE1RA_1LC1RF_1RD0RE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16477_10 : ~halts (TM_from_str "1RB1LG_0LB1LC_1LD0LG_1RE1RA_1RB1RF_1RD0RE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16477_11 : ~halts (TM_from_str "1RB1LG_0LB1LC_1RD0LA_1LA0RE_1RF0LD_0RD0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16477_12 : ~halts (TM_from_str "1RB1LG_0LC---_---1RD_0RE0LF_1LF0RF_0LA1RB_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_---1LD_0LE0RF_1RF0LF_0RA1LB_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16477_13 : ~halts (TM_from_str "1RB1LG_0LC---_0LA0RD_1RE0LC_0RF1LG_1LC1RE_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0RA0LD_1LE0RC_0LF1RG_1RC1LE_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16477_14 : ~halts (TM_from_str "1RB1LG_0LC---_0LA0RD_1RE0LC_0RF1RC_1LC0LA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0RA0LD_1LE0RC_0LF1LC_1RC0RA_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
