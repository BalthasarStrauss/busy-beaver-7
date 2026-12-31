(* SBC7_14277.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14277) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14277_00 : ~halts (TM_from_str "1RB0LF_1RC0LD_0LB1RE_1LB1RD_1RF---_0RB0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14277_01 : ~halts (TM_from_str "1RB0LF_1RC0LD_0LD---_0LE1LD_1RE1RF_0LG0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_14277_02 : ~halts (TM_from_str "1RB0LF_1RC0LD_0RD0RB_1LE0RF_0LA---_1RB1LG_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14277_03 : ~halts (TM_from_str "1RB0LF_1RC0LD_0RD0RD_1RE1LA_1RF0RB_1LB0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14277_04 : ~halts (TM_from_str "1RB0LF_1RC0LD_0RD0RD_1RE1LA_1RF0RG_1LB0RB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14277_05 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB---_0LE1LD_1RE1RA_0RG1RF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14277_06 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB---_0LE1LD_1RE1RF_1RB0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_14277_07 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB0RB_0RE0LE_0RA---_1LG1RG_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14277_08 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1LE_1LG1LE_0LA0RE_0LD0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1RE_1RG1RE_0RA0LE_0RD0LE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14277_09 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1LE_1LG1LE_0LA0RE_0LD1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1RE_1RG1RE_0RA0LE_0RD1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14277_10 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1LE_1LG1LE_0LA0RE_0LD1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1RE_1RG1RE_0RA0LE_0RD1LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14277_11 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1LF_0LA0RE_0LF1RG_1LB1LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1RF_0RA0LE_0RF1LG_1RB1RD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14277_12 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1LF_1LG1LE_0LA0RE_0LD0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1RF_1RG1RE_0RA0LE_0RD0LE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14277_13 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RE_0RA1LE_0LA0LG_1LB0RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1LE_0LA1RE_0RA0RG_1RB0LA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14277_14 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RE_0RA1LE_0LA1LG_0LD0RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1LE_0LA1RE_0RA1RG_0RD0LF_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
