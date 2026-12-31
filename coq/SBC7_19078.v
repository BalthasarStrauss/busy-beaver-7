(* SBC7_19078.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19078) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1001 d1a=1001 *)
Lemma sbc7_19078_00 : ~halts (TM_from_str "1RB0RF_0LC0RE_---1LD_1LA0LF_1RD1RD_1LB1RG_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A E [1] [1] [0;1] [1] [1;0;1;1] [1;0;0;1] [0;1;0;1] [1;0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1001 d1a=1001 *)
Lemma sbc7_19078_01 : ~halts (TM_from_str "1RB0RF_0LC0RE_---1LD_1LA0LF_1RD1RD_1LB1RG_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A E [1] [1] [0;1] [1] [1;0;1;1] [1;0;0;1] [0;1;0;1] [1;0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19078_02 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RA1RD_1LD0LE_1RA0LF_0LC1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19078_03 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RE1LD_1LA0LF_1RD0RE_1LB1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19078_04 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD0LC_1LE1LG_1RF1LA_1RD1LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LE_1RD0RC_1RE1RG_1LF1RA_1LD1RB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19078_05 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD0RB_1RB0LF_1RA1LG_0RB1RC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19078_06 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LD_1RB0LF_1RA1LG_0RB1RC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19078_07 : ~halts (TM_from_str "1RB0RF_0LC0RE_1RA1RD_1LE0LF_1RA0LD_0LC1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_19078_08 : ~halts (TM_from_str "1RB0RF_0LC0RE_1RB1LD_0LE0LC_1RA0RG_0RB1LF_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_19078_09 : ~halts (TM_from_str "1RB0RF_0LC0RF_---1LD_1LE0LC_1RA0LG_1RE0LD_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LF_---1RD_1RE0RC_1LA0RG_1LE0RD_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A D [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_19078_10 : ~halts (TM_from_str "1RB0RF_0LC0RF_---1LD_1LE0LC_1RB0LG_1RG0LD_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LF_---1RD_1RE0RC_1LB0RG_1LG0RD_1LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A D [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19078_11 : ~halts (TM_from_str "1RB0RF_0LC0RF_0LD1LD_1LE1LG_0LF0LB_1RG0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LF_0RD1RD_1RE1RG_0RF0RB_1LG0LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19078_12 : ~halts (TM_from_str "1RB0RF_0LC0RF_1RD1LB_0RE0LA_1LB1RC_0RG0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_19078_13 : ~halts (TM_from_str "1RB0RF_0LC0RG_0LD1RC_1LE1RD_1RA0LB_1RG---_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19078_14 : ~halts (TM_from_str "1RB0RF_0LC0RG_0LE1LD_1LE0LE_1RA0LB_---1RA_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LG_0RE1RD_1RE0RE_1LA0RB_---1LA_1RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.
