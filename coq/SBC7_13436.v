(* SBC7_13436.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13436) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13436_00 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD1RF_1LB1LE_1LF0LA_1RG0RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RD1LF_1RB1RE_1RF0RA_1LG0LA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13436_01 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD1RF_1LB1LE_1LF0LA_1RG0RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RD1LF_1RB1RE_1RF0RA_1LG0LA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13436_02 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD1RF_1LB1LE_1LF0LA_1RG0RA_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RD1LF_1RB1RE_1RF0RA_1LG0LA_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13436_03 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD1RF_1LB1LE_1LF0LG_0RA0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RD1LF_1RB1RE_1RF0RG_0LA0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13436_04 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD1RF_1RB0RA_---0LF_0RG1LD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13436_05 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD1RF_1RB0RA_---0LF_0RG1LD_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13436_06 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD1RG_1LB1LE_0LF0LA_1LD0RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RD1LG_1RB1RE_0RF0RA_1RD0LE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13436_07 : ~halts (TM_from_str "1RB0LC_0RC1LF_0LD---_1RE1LF_0RF0LA_1LG0RG_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RF_0RD---_1LE1RF_0LF0RA_1RG0LG_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_13436_08 : ~halts (TM_from_str "1RB0LC_0RC1LF_0RD0LA_1RE1RG_0LB---_1LG0RG_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C A [0] [0] [0;1;0] [0] [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_13436_09 : ~halts (TM_from_str "1RB0LC_0RC1LF_0RD0LB_1LE0RA_1RC---_1LG0LE_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RF_0LD0RB_1RE0LA_1LC---_1RG0RE_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13436_10 : ~halts (TM_from_str "1RB0LC_0RC1LF_0RD0LG_1LE1RF_1LA0RB_0RE0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_13436_11 : ~halts (TM_from_str "1RB0LC_0RC1LF_1LD0RG_0RE---_1RB1LF_1LE0LA_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RF_1RD0LG_0LE---_1LB1RF_1RE0RA_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_13436_12 : ~halts (TM_from_str "1RB0LC_0RC1LF_1LD0RG_0RE---_1RE1LF_1LE0LA_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RF_1RD0LG_0LE---_1LE1RF_1RE0RA_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13436_13 : ~halts (TM_from_str "1RB0LC_0RC1LF_1LD1RE_0LE1RB_0RG1RC_---0RA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13436_14 : ~halts (TM_from_str "1RB0LC_0RC1LG_0LD1RE_1RE1LF_0RF0LB_1LC0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RG_0RD1LE_1LE1RF_0LF0RB_1RC0LC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
