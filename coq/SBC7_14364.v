(* SBC7_14364.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14364) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14364_00 : ~halts (TM_from_str "1RB0LG_0RC1LF_1RD1RE_1LE0LB_0RA1RF_0LD0LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1LD1LE_1RE0RB_0LA1LF_0RD0RA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14364_01 : ~halts (TM_from_str "1RB0LG_0RC1LF_1RD1RG_0LD1LE_1LB---_0LG0LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1LD1LG_0RD1RE_1RB---_0RG0RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14364_02 : ~halts (TM_from_str "1RB0LG_0RC1LF_1RD1RG_0LE---_1LB1LE_0LG0LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1LD1LG_0RE---_1RB1RE_0RG0RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14364_03 : ~halts (TM_from_str "1RB0LG_0RC1LG_1LD0LF_0LE0RA_1RB1LC_0RA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RG_1RD0RF_0RE0LA_1LB1RC_0LA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14364_04 : ~halts (TM_from_str "1RB0LG_0RC1LG_1LD0RD_0LE1LF_1RB1LC_1RA---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RG_1RD0LD_0RE1RF_1LB1RC_1LA---_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14364_05 : ~halts (TM_from_str "1RB0LG_0RC1LG_1LD1LE_0LC1RD_1RF0LF_0LA0RB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RG_1RD1RE_0RC1LD_1LF0RF_0RA0LB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14364_06 : ~halts (TM_from_str "1RB0LG_0RC1LG_1RD1RG_0RE---_1LF1RA_0LA0RC_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G G A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14364_07 : ~halts (TM_from_str "1RB0LG_0RC1RA_0RD0RE_1LD1LE_0LA0LF_1RB---_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LA_0LD0LE_1RD1RE_0RA0RF_1LB---_1RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011110 d1a=- *)
Lemma sbc7_14364_08 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD0RE_0LE1LA_1RD1LF_0RB1LF_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [0] [1;0;1] [0] [0;1;1;0;1;0] [0;1;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14364_09 : ~halts (TM_from_str "1RB0LG_0RC1RB_0RD1RB_1LD1LE_0LF0LA_1RB1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_0LD1LB_1RD1RE_0RF0RA_1LB1RE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E F [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14364_10 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LC1LD_0LE0LG_0LF0RA_1RD---_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RC1RD_0RE0RG_0RF0LA_1LD---_1RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14364_11 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LC1LD_0LE0LG_1LF0RA_1RB---_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RC1RD_0RE0RG_1RF0LA_1LB---_1RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14364_12 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1RE_0LE0RA_1RG0RF_0LC---_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_14364_13 : ~halts (TM_from_str "1RB0LG_0RC1RB_1RD1RE_1LE1LF_0RB1LD_0LD0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1LD1LE_1RE1RF_0LB1RD_0RD0RA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14364_14 : ~halts (TM_from_str "1RB0LG_0RC1RC_0LD1RE_1LB1LF_0RF0LA_1LC0RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LC_0RD1LE_1RB1RF_0LF0RA_1RC0LC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F C B [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
