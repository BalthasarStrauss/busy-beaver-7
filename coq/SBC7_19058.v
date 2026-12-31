(* SBC7_19058.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19058) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19058_00 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LF1LC_1LB0RB_0LG0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19058_01 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LF1LE_1LB0RB_0LG0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19058_02 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LF1LE_1LB0RB_0LG0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_19058_03 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RE_1LE1LC_1LF1RF_1RG0LA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1;1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_19058_04 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RE_1LE1LC_1LF1RF_1RG0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1;1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_19058_05 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RE_1RF0LE_0LD1LB_1RG---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [0] [0] [1;1;0] [1;1;1] [1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=101 d1a=- *)
Lemma sbc7_19058_06 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB1LE_1RE1LB_1LG0RF_---1RA_1RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E A [1] [0] [1] [0] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19058_07 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD0LE_1RF1RC_0RB1LC_1RG1RF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G E [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19058_08 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD0RD_1LA1RA_1LF0RG_1LG---_1LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_19058_09 : ~halts (TM_from_str "1RB0RE_1RC0LD_1RD1RA_1LE0RB_0LF1LD_1LB0LG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RD_1LD1LA_1RE0LB_0RF1RD_1RB0RG_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [0] [1] [1;1;0] [1] [1;1;0;1;0;1] [0;1;0;1;0;1] [1;1;0;1;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19058_10 : ~halts (TM_from_str "1RB0RE_1RC0LE_0RD0LB_1LE1LG_0LF1RC_1RC1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RE_0LD0RB_1RE1RG_0RF1LC_1LC1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19058_11 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LD1RF_0LF0RA_0RC1LD_1RE1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19058_12 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LD1RF_0LF0RB_0RC1LG_1RE0LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19058_13 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD---_1RE1RA_1LF0RD_1LG0LE_0LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19058_14 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD---_1RE1RA_1LF0RD_1RG0LE_0LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
