(* SBC7_19354.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19354) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19354_00 : ~halts (TM_from_str "1RB1LB_0LC0RC_---1LD_1LE0LB_1RF1RA_1LD1RG_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19354_01 : ~halts (TM_from_str "1RB1LB_0LC0RC_---1LD_1LE0LB_1RF1RA_1RB1RG_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_19354_02 : ~halts (TM_from_str "1RB1LB_0LC0RC_1LF1LD_0LE---_1LA0LB_0RG0RG_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LC_1RF1RD_0RE---_1RA0RB_0LG0LG_1LE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19354_03 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA0LC_1RE0RG_1RF0LF_0LF0RA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LD_1RA0RC_1LE0LG_1LF0RF_0RF0LA_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19354_04 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA0LC_1RE1RB_1RF1LB_1LB0RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LD_1RA0RC_1LE1LB_1LF1RB_1RB0LG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19354_05 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA0LC_1RE1RB_1RF1LB_1LB1RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LD_1RA0RC_1LE1LB_1LF1RB_1RB1LG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19354_06 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA0LC_1RE1RG_0RF1LB_1RB0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LD_1RA0RC_1LE1LG_0LF1RB_1LB0RA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19354_07 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA0LC_1RE1RG_0RF1LB_1RB0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LD_1RA0RC_1LE1LG_0LF1RB_1LB0RF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19354_08 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA0LC_1RE1RG_0RF1LG_1RB0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LD_1RA0RC_1LE1LG_0LF1RG_1LB0RA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19354_09 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA0LC_1RE1RG_0RF1LG_1RB0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LD_1RA0RC_1LE1LG_0LF1RG_1LB0RF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19354_10 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA0LC_1RE1RG_1RF0LF_0LF0RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LD_1RA0RC_1LE1LG_1LF0RF_0RF0LA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19354_11 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA0LC_1RE1RG_1RF1LB_0LF0RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LD_1RA0RC_1LE1LG_1LF1RB_0RF0LA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19354_12 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA0LC_1RE1RG_1RF1LG_0LF0RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LD_1RA0RC_1LE1LG_1LF1RG_0RF0LA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19354_13 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA0RB_0RE0LC_1LB1RF_0RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D G [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19354_14 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA0RB_0RE0LC_1LB1RF_1RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F B [1] [1] [1;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.
