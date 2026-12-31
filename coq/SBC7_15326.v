(* SBC7_15326.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15326) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15326_00 : ~halts (TM_from_str "1RB1LB_0LB1LC_1LD0RA_1RE0RB_1RB1RF_0RG0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_15326_01 : ~halts (TM_from_str "1RB1LB_0LB1RC_1LD1RE_---0LE_0RF1LF_1LA0RG_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011000 d1a=- *)
Lemma sbc7_15326_02 : ~halts (TM_from_str "1RB1LB_0LC---_0LE0RD_1RE0RA_1LF0RG_1LD1LE_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_0RE0LD_1LE0LA_1RF0LG_1RD1RE_0RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [0] [0;1;0] [0] [0;1;1;1;1;0] [0;1;1;0;0;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_15326_03 : ~halts (TM_from_str "1RB1LB_0LC---_1LD1RD_1RE0LE_0LF1LF_0LA0RG_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RD1LD_1LE0RE_0RF1RF_0RA0LG_0LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A D [1] [0] [1;0;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_15326_04 : ~halts (TM_from_str "1RB1LB_0LC---_1LD1RD_1RE0LG_0LF1LF_0LA0RG_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RD1LD_1LE0RG_0RF1RF_0RA0LG_0LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A D [1] [0] [1;0;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_15326_05 : ~halts (TM_from_str "1RB1LB_0LC---_1LG1RD_0LD0RE_1RF0RA_0LA0RC_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RG1LD_0RD0LE_1LF0LA_0RA0LC_1RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G C [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15326_06 : ~halts (TM_from_str "1RB1LB_0LC---_1LG1RD_0LD0RE_1RF0RA_0RB0RC_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RG1LD_0RD0LE_1LF0LA_0LB0LC_1RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15326_07 : ~halts (TM_from_str "1RB1LB_0LC---_1RD0RC_0RE1LG_1LF0LA_0LA0RF_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1LD0LC_0LE1RG_1RF0RA_0RA0LF_0RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15326_08 : ~halts (TM_from_str "1RB1LB_0LC---_1RD0RC_0RE1LG_1LF0LA_0LA1RB_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1LD0LC_0LE1RG_1RF0RA_0RA1LB_0RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_15326_09 : ~halts (TM_from_str "1RB1LB_0LC---_1RF0LD_0LE1RF_1RF1LG_0RG0LA_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1LF0RD_0RE1LF_1LF1RG_0LG0RA_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D G B [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_15326_10 : ~halts (TM_from_str "1RB1LB_0LC---_1RF0LD_1RE0LF_1LA1RC_0RD1LG_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D F [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_15326_11 : ~halts (TM_from_str "1RB1LB_0LC---_1RF0RD_0LE0LG_1RC1LD_1LF0RE_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E C [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15326_12 : ~halts (TM_from_str "1RB1LB_0LC---_1RF1LD_1LE1LC_0RA0RF_0RD0LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1LF1RD_1RE1RC_0LA0LF_0LD0RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15326_13 : ~halts (TM_from_str "1RB1LB_0LC---_1RG0LD_0RE0LF_1LF1RC_0RA0RB_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15326_14 : ~halts (TM_from_str "1RB1LB_0LC---_1RG0LD_0RE0LF_1LF1RC_0RA1RD_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
