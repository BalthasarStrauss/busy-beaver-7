(* SBC7_14443.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14443) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_14443_00 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LD0RE_1LB0LD_1RF---_1RA0RG_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E G [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_14443_01 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LD1RE_0LG0LE_0RF1LF_0LA0RB_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_14443_02 : ~halts (TM_from_str "1RB0LG_1RC0LD_1RD1RG_1LE0RB_0LF0LB_1RB1LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [0;0] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_14443_03 : ~halts (TM_from_str "1RB0LG_1RC0LE_0LD0RF_0RF1RE_1LB0LE_1RG---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F D [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_14443_04 : ~halts (TM_from_str "1RB0LG_1RC0LE_0LD0RF_1LA1LB_1LC0RB_0RA---_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RE_0RD0LF_1RA1RB_1RC0LB_0LA---_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [0] [0] [1;0;1;0] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_14443_05 : ~halts (TM_from_str "1RB0LG_1RC0LE_0LD0RF_1LA1LB_1LC0RB_0RA---_0LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RE_0RD0LF_1RA1RB_1RC0LB_0LA---_0RD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [0] [0] [1;0;1;0] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_14443_06 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD1RG_1LB0RG_0RE1LF_0LD1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G B [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14443_07 : ~halts (TM_from_str "1RB0LG_1RC0LF_0LC0RD_1RE---_1LF0RA_1RC1LG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RF_0RC0LD_1LE---_1RF0LA_1LC1RG_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14443_08 : ~halts (TM_from_str "1RB0LG_1RC0LF_0LC0RD_1RE---_1LF0RA_1RC1LG_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RF_0RC0LD_1LE---_1RF0LA_1LC1RG_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14443_09 : ~halts (TM_from_str "1RB0LG_1RC0LF_0LD---_1RE0RD_1LF0RA_1RD1LG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RF_0RD---_1LE0LD_1RF0LA_1LD1RG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14443_10 : ~halts (TM_from_str "1RB0LG_1RC0LF_0LD---_1RE0RD_1LF0RA_1RD1LG_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RF_0RD---_1LE0LD_1RF0LA_1LD1RG_0RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14443_11 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD1LA_0LE1LD_1RA0LC_0RE0RE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RF_1RD1RA_0RE1RD_1LA0RC_0LE0LE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14443_12 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD1LF_1RG0LE_---1LF_0LA0RF_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RF_1RD1RF_1LG0RE_---1RF_0RA0LF_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14443_13 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD1RD_0LA1RE_0LA1LB_0LF1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RF_1RD1LD_0RA1LE_0RA1RB_0RF1RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14443_14 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD1RE_0RE0LE_0LF1LB_0LA0RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RF_1RD1LE_0LE0RE_0RF1RB_0RA0LD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
