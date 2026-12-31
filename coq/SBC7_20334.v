(* SBC7_20334.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20334) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20334_00 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD1LC_0LB1RG_0RF1LB_1RA1LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20334_01 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD1LC_0LE1RF_---1LB_1RA0LG_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=101110 d1=110110 d1a=- *)
Lemma sbc7_20334_02 : ~halts (TM_from_str "1RB1RF_1RC0LF_0LD---_1LE1LD_0RA0LG_1RE0RE_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RF_0RD---_1RE1RD_0LA0RG_1LE0LE_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B E [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_20334_03 : ~halts (TM_from_str "1RB1RF_1RC0LF_0RD0RA_0LE---_1LB0RB_0LG1LG_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_20334_04 : ~halts (TM_from_str "1RB1RF_1RC0LF_0RD0RA_0LE---_1LB0RG_0LE1LE_1LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20334_05 : ~halts (TM_from_str "1RB1RF_1RC0LF_0RD0RG_1LE1RB_0LB0LA_1RD0LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20334_06 : ~halts (TM_from_str "1RB1RF_1RC0LF_0RD1RG_1LE1RB_0LB0LA_1RD0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20334_07 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD1LG_---0RE_0LA1LE_0LC0RE_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD1RG_---0LE_0RA1RE_0RC0LE_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20334_08 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD1LG_---0RE_0LA1LE_0LC0RE_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD1RG_---0LE_0RA1RE_0RC0LE_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20334_09 : ~halts (TM_from_str "1RB1RF_1RC0LF_1RD0RA_1RE1LD_1LB0RG_1RC1LE_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20334_10 : ~halts (TM_from_str "1RB1RF_1RC0LF_1RD0RA_1RE1LD_1LB0RG_1RC1LE_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20334_11 : ~halts (TM_from_str "1RB1RF_1RC0LF_1RD0RA_1RE1LD_1LB1RG_1RC1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20334_12 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD---_0LF0RE_0RG0LC_1RG1LD_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20334_13 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD0RA_1LE0LD_0LA1LF_0LE0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RG_1RD0LA_1RE0RD_0RA1RF_0RE0LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D F [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001000 d1=101000 d1a=1 *)
Lemma sbc7_20334_14 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD0RC_0RA0LE_1LF0LB_1LB0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RG_1RD0LC_0LA0RE_1RF0RB_1RB0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G B [1] [0] [0;1;1] [0] [0;0;1;0;0;0] [1;0;1;0;0;0] [0;1;1;0;1;1] [1] [0;0;0;0] 15000%N. Qed.
