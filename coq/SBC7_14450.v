(* SBC7_14450.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14450) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14450_00 : ~halts (TM_from_str "1RB0LG_1RC0RG_0RD0LF_1LE0LB_0RE1RF_1LA0RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14450_01 : ~halts (TM_from_str "1RB0LG_1RC0RG_0RD1LE_1LE---_1LF0RA_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LG_0LD1RE_1RE---_1RF0LA_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14450_02 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD1LF_1RB1LE_0LC0LD_0LG0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LG_1RD1RF_1LB1RE_0RC0RD_0RG0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14450_03 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD1LF_1RB1LE_0LC0LD_1LG0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LG_1RD1RF_1LB1RE_0RC0RD_1RG0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14450_04 : ~halts (TM_from_str "1RB0LG_1RC0RG_1RD---_0LE0RG_1RF0LF_0RA1LF_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14450_05 : ~halts (TM_from_str "1RB0LG_1RC0RG_1RD---_1LE0LA_1LA0LF_0LA1LE_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LG_1LD---_1RE0RA_1RA0RF_0RA1RE_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_14450_06 : ~halts (TM_from_str "1RB0LG_1RC0RG_1RD0LE_0LC---_1LG1LF_1RC0LE_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14450_07 : ~halts (TM_from_str "1RB0LG_1RC0RG_1RD0LF_1RE0RA_1LC0RA_1LC0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14450_08 : ~halts (TM_from_str "1RB0LG_1RC1LA_0LC1RD_0RE---_1LF0RF_0LB0RD_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RA_0RC1LD_0LE---_1RF0LF_0RB0LD_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14450_09 : ~halts (TM_from_str "1RB0LG_1RC1LA_0RD0LF_1LE0LB_0RE1RF_1LA0RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14450_10 : ~halts (TM_from_str "1RB0LG_1RC1LA_0RD0RC_1LE1RF_0LF0RF_1LB0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RA_0LD0LC_1RE1LF_0RF0LF_1RB0RE_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E A [1] [0] [0;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14450_11 : ~halts (TM_from_str "1RB0LG_1RC1LA_1LD0RF_0LB1LE_---1RF_0RC1LB_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RA_1RD0LF_0RB1RE_---1LF_0LC1RB_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14450_12 : ~halts (TM_from_str "1RB0LG_1RC1LA_1LD0RF_1LG1LE_---1RF_0RC1LB_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RA_1RD0LF_1RG1RE_---1LF_0LC1RB_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14450_13 : ~halts (TM_from_str "1RB0LG_1RC1LA_1LD1RD_0RF0LE_1RA1LD_1RC0RB_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D B [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=10111 d1a=1 *)
Lemma sbc7_14450_14 : ~halts (TM_from_str "1RB0LG_1RC1LA_1LD1RF_1LA1LE_---1LB_0LF0RA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RA_1RD1LF_1RA1RE_---1RB_0RF0LA_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1;1;1] [1;0;1;1;1] [1;1;1;1;1] [1] [0;0;1;1;1] 15000%N. Qed.
