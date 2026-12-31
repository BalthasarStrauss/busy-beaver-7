(* SBC7_15367.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15367) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_15367_00 : ~halts (TM_from_str "1RB1LB_1RC0LC_1LD0RG_1LG1LE_0RB0LF_1LE---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RC_1RD0LG_1RG1RE_0LB0RF_1RE---_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0] [1] [0;0;1;1] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_15367_01 : ~halts (TM_from_str "1RB1LB_1RC0LC_1LD1RG_0LA0LE_1LB0RF_0RC---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B G [1] [0] [0;1] [0] [1;0;0;0] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_15367_02 : ~halts (TM_from_str "1RB1LB_1RC0LC_1LD1RG_0LA0LE_1RD0RF_0RC---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B G [1] [0] [0;1] [0] [1;0;0;0] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15367_03 : ~halts (TM_from_str "1RB1LB_1RC0LD_1RD1RF_1LE0RB_0LA0LB_0RG---_1LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [0;0] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15367_04 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RA_1LB1LD_0LC0LF_0LG0LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LA_1RB1RD_0RC0RF_0RG0RA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15367_05 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RA_1LB1LD_0LC0LF_1LA0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LA_1RB1RD_0RC0RF_1RA0RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15367_06 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RA_1LB1LD_0LC0LF_1LG0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LA_1RB1RD_0RC0RF_1RG0RA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15367_07 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RA_1LB1LD_0LC0LF_1LG0LA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LA_1RB1RD_0RC0RF_1RG0RA_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_15367_08 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RA_1LE1LE_1LG0LF_1LE0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LA_1RE1RE_1RG0RF_1RE0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_15367_09 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RA_1LF1LE_0RG0LD_1RG0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LA_1RF1RE_0LG0RD_1LG0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D F [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_15367_10 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RA_1LG1LE_---0LF_1LG0LC_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LA_1RG1RE_---0RF_1RG0RC_1LF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D G [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15367_11 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RC_1LB0RG_0LA1LF_---1RG_1LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15367_12 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RC_1LB0RG_0LA1RF_0LG---_1LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15367_13 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RC_1LB1RF_0LA1RE_0RC0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15367_14 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RC_1LB1RF_0LA1RE_0RC1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
