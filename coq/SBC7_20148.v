(* SBC7_20148.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20148) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20148_00 : ~halts (TM_from_str "1RB1RD_0RC0RC_0RD1RC_1LD1LE_1LB0LF_0LA0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LC_0LD1LC_1RD1RE_1RB0RF_0RA0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20148_01 : ~halts (TM_from_str "1RB1RD_0RC0RC_1LD0RA_1LE0RB_0RF0LC_1RC1LG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A B [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20148_02 : ~halts (TM_from_str "1RB1RD_0RC0RC_1RD1LF_1LE1RB_1LC0LE_0LB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LC_1LD1RF_1RE1LB_1RC0RE_0RB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20148_03 : ~halts (TM_from_str "1RB1RD_0RC0RC_1RD1LG_1LE0RE_1RC0LF_0LA0LF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20148_04 : ~halts (TM_from_str "1RB1RD_0RC0RC_1RD1LG_1LE0RF_0LA0LE_1RC0LE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_20148_05 : ~halts (TM_from_str "1RB1RD_0RC0RE_0LD0RG_1LE0LG_1RC0LF_0LD0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A C [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20148_06 : ~halts (TM_from_str "1RB1RD_0RC0RE_0LD0RG_1LE0LG_1RC0LF_0LD0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G E [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_20148_07 : ~halts (TM_from_str "1RB1RD_0RC0RE_0LD0RG_1LE0LG_1RC0LF_0LD0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A C [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20148_08 : ~halts (TM_from_str "1RB1RD_0RC0RE_0LD0RG_1LE0LG_1RC0LF_0LD0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G E [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20148_09 : ~halts (TM_from_str "1RB1RD_0RC0RE_0RD0LA_1LD1LE_0LF0LG_0RB---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LE_0LD0RA_1RD1RE_0RF0RG_0LB---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_20148_10 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD0RA_1LA0LE_1LB0LC_0LA1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20148_11 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD1RA_0LE---_1LF0LF_0RC0RG_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20148_12 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD1RA_0LE---_1LF0LF_0RC0RG_0LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_20148_13 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD1RA_0LE---_1LF1LB_0RC0LG_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_20148_14 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD1RA_0LE---_1LG0LF_0RC0LG_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
