(* SBC7_20330.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20330) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20330_00 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RC_0RA0LE_1LG1LD_1RD0RE_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_20330_01 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RF_1LE0LE_1RF1LC_1RD1RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20330_02 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LE_1RG0LC_0RA0LC_1RE0RC_1LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20330_03 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LE_1RG1RC_0RA0LC_1RE0RC_1RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20330_04 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RD_0RF0LE_1LG1LD_1RC0RB_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20330_05 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RF_0LE0LE_0LA1LE_1RD0RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20330_06 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RF_1RC0LE_0LA1LE_1RD0RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20330_07 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RF_1RC0LE_0LA1LE_1RD0RG_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20330_08 : ~halts (TM_from_str "1RB1RF_1RC---_1RD1RF_1LD0LE_0LA1LE_1RD0RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20330_09 : ~halts (TM_from_str "1RB1RF_1RC0LA_0RD0LE_1LE1RA_0LB0RG_1LE---_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20330_10 : ~halts (TM_from_str "1RB1RF_1RC0LA_0RD0LE_1LE1RA_0LB0RG_1LE---_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20330_11 : ~halts (TM_from_str "1RB1RF_1RC0LA_0RD0LF_1LE1RA_0LB0RC_1LE0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20330_12 : ~halts (TM_from_str "1RB1RF_1RC0LA_0RD1LG_1LE1RA_0LB0LC_0LE---_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20330_13 : ~halts (TM_from_str "1RB1RF_1RC0LA_1LD0LG_1LF1LE_0LC0LD_0RG---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RA_1RD0RG_1RF1RE_0RC0RD_0LG---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20330_14 : ~halts (TM_from_str "1RB1RF_1RC0LA_1RD0LG_1LE0RB_1LA0LE_0RC1LE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
