(* SBC7_14100.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14100) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_14100_00 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RG_1LA0RB_1RC1LF_0RF0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14100_01 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1LA_0LC0RB_1LD0LF_0RF1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14100_02 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1LA_0LC0RB_1LD1LF_0RF0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14100_03 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1LA_0LC0RB_1LD1LF_0RG---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14100_04 : ~halts (TM_from_str "1RB0LF_0LB0RC_0LD0RE_1RE0LG_1LA0RG_0RE1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_0RD0LE_1LE0RG_1RA0LG_0LE1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14100_05 : ~halts (TM_from_str "1RB0LF_0LB0RC_0LD1RF_1RE0LG_1LA0RG_0RE0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_14100_06 : ~halts (TM_from_str "1RB0LF_0LB0RC_0RD0RF_1LE0RG_1LA0LE_1LD1RB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_0LD0LF_1RE0LG_1RA0RE_1RD1LB_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_14100_07 : ~halts (TM_from_str "1RB0LF_0LB0RC_0RD0RF_1LE1LA_1LA0LG_1LD1RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_0LD0LF_1RE1RA_1RA0RG_1RD1LB_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14100_08 : ~halts (TM_from_str "1RB0LF_0LB0RC_1LD1RG_0LE0RF_1RF0LA_0RC---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14100_09 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD---_1RE0RG_0LE1LA_0LD0RA_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD---_1LE0LG_0RE1RA_0RD0LA_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14100_10 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD---_1RE0RG_0LE1LA_0LD0RA_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD---_1LE0LG_0RE1RA_0RD0LA_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14100_11 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD---_1RE0RG_0LE1LA_0LD0RA_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD---_1LE0LG_0RE1RA_0RD0LA_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14100_12 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD0LD_1LE0LG_0RA1LF_1LC---_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD0RD_1RE0RG_0LA1RF_1RC---_0LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14100_13 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1LE_0RE1RG_1LF0RF_0LC0LA_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD1RE_0LE1LG_1RF0LF_0RC0RA_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14100_14 : ~halts (TM_from_str "1RB0LF_0LB1LC_1LD0LB_1RE1RA_1LC1RF_0RG0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
