(* SBC7_17856.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17856) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_17856_00 : ~halts (TM_from_str "1RB0LG_1RC1LE_1RD1LC_0RE0RF_1LA1LB_1LG1RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1LD1RC_0LE0LF_1RA1RB_1RG1LD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D D E [1] [0] [0;1;0;1] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_17856_01 : ~halts (TM_from_str "1RB0LG_1RC1LF_0RD1RE_1LC1RE_0RF0LF_1LA0LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RF_0LD1LE_1RC1LE_0LF0RF_1RA0RB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B G [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17856_02 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RB_---0LE_1LA1LF_0LB0RB_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LB_---0RE_1RA1RF_0RB0LB_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17856_03 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RB_0RF0LE_1LA1LC_---0LB_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LB_0LF0RE_1RA1RC_---0RB_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17856_04 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RB_1RF0LE_1LA1LD_---1RB_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LB_1LF0RE_1RA1RD_---1LB_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17856_05 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD---_1LA1LD_0RA0LF_0RF0RA_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD---_1RA1RD_0LA0RF_0LF0LA_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A D [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17856_06 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LE_1LA1LD_0RA0LF_---0RA_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1RE_1RA1RD_0LA0RF_---0LA_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A D [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17856_07 : ~halts (TM_from_str "1RB0RA_0LC---_0LF1LD_0LE0LC_1LF0RC_0RG0LA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC---_0RF1RD_0RE0RC_1RF0LC_0LG0RA_1LE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17856_08 : ~halts (TM_from_str "1RB0RA_0LC---_0LF1LD_1RE1LB_1LF0RD_0RA0LG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC---_0RF1RD_1LE1RB_1RF0LD_0LA0RG_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17856_09 : ~halts (TM_from_str "1RB0RA_0LC---_0LF1LD_1RE1LB_1LF0RD_0RA0LG_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC---_0RF1RD_1LE1RB_1RF0LD_0LA0RG_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17856_10 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LD1LC_1RE0LB_---0RF_0RD1RA_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0RG_1RD1RC_1LE0RB_---0LF_0LD1LA_0LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17856_11 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LE1RD_1LE0LC_1RB0LF_1LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LA_0RE1LD_1RE0RC_1LB0RF_1RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17856_12 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LD1LC_0LE0LB_0RF0LF_0RG---_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LG_1RD1RC_0RE0RB_0LF0RF_0LG---_0LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17856_13 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LD1LC_0LE0LB_1LF0RA_1LG---_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LG_1RD1RC_0RE0RB_1RF0LA_1RG---_0LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17856_14 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LD1LC_0LE0LB_1LF1LF_0RA---_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LG_1RD1RC_0RE0RB_1RF1RF_0LA---_0LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.
