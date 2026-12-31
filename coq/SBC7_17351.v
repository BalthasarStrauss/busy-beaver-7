(* SBC7_17351.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17351) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17351_00 : ~halts (TM_from_str "1RB1RG_1RC1LF_0RD0LE_1LE1LA_0LB---_0LC0RA_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RF_0LD0RE_1RE1RA_0RB---_0RC0LA_0LD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17351_01 : ~halts (TM_from_str "1RB1RG_1RC1LF_0RD0LE_1LE1LA_0LB---_0LC0RA_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RF_0LD0RE_1RE1RA_0RB---_0RC0LA_0LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17351_02 : ~halts (TM_from_str "1RB1RG_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC0RA_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC0LA_0LD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17351_03 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD---_0LF0RE_0RA0LC_1RE1LD_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_17351_04 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD0RA_0LF0RE_---0RD_0LG0RF_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RF_1RD0LA_0RF0LE_---0LD_0RG0LF_1RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G B [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_17351_05 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD0RA_0LF0RE_1LB0RD_0LE0RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RF_1RD0LA_0RF0LE_1RB0LD_0RE0LF_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_17351_06 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD0RF_1LB1LE_0RE1LC_0LC0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RF_1RD0LF_1RB1RE_0LE1RC_0RC0LA_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [0;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_17351_07 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD0RF_1LB1LE_1LD1LC_0LC0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RF_1RD0LF_1RB1RE_1RD1RC_0RC0LA_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [0;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_17351_08 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD0RF_1LB1LE_1LD1LC_0LE0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RF_1RD0LF_1RB1RE_1RD1RC_0RE0LA_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_17351_09 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD1LE_1RF0LC_1LA1RF_---0RA_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17351_10 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD---_1LE0RF_1LA0RB_0RA1RE_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_17351_11 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD0RC_1LE0LA_0LG0LB_0RF0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17351_12 : ~halts (TM_from_str "1RB1RG_1RC1LG_0LD---_1RF0LE_1LG1LD_1RA0RC_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17351_13 : ~halts (TM_from_str "1RB1RG_1RC1LG_0LD---_1RF0LE_1LG1LD_1RA1RF_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17351_14 : ~halts (TM_from_str "1RB1RG_1RC1LG_1LD---_0LF0RE_0RA0LC_1RE1RC_0RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
