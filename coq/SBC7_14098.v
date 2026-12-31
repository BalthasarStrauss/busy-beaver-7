(* SBC7_14098.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14098) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14098_00 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD0RB_1RE0LE_1LA1RF_1LD---_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14098_01 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD0RB_1RE0LF_1LA1RF_1LA---_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14098_02 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD1LA_1LB---_0RA1LF_0LD0RB_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14098_03 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0LA_0RA1LA_1LF0LD_0RD---_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14098_04 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RA_0RF0LA_1LD0RF_1LF1RC_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_14098_05 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RA_0RF0LE_0LF0LC_1RF1RC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_14098_06 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RD_1LE0LC_1LF1RF_1RA0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [1] [1] [1;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14098_07 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RE_1RG1RA_0RG1RF_1LA---_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14098_08 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RF_0RB0LA_0LD1RC_1LA---_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14098_09 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1RD_0RB0LE_0LF1RE_0RA1LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14098_10 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1RD_0RB0LE_0LF1RE_0RC1LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14098_11 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD---_1LA0RF_0LA1RD_1LA0RE_1LB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14098_12 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD---_1LA0RF_0LA1RD_1LA0RE_1LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_14098_13 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD---_1LE0LF_1RD1LF_0LG0RA_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD---_1RE0RF_1LD1RF_0RG0LA_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [0] [0;1;1] [0] [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14098_14 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0LD_1LE0RF_1LA0LF_0RB0LD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.
