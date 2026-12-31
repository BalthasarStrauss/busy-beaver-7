(* SBC7_15024.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15024) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15024_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LB_0LE0LG_0RA0RA_1RG1RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RB_0RE0RG_0LA0LA_1LG1LB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15024_01 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LB_0LE0LG_0RA0RD_1RG0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RB_0RE0RG_0LA0LD_1LG0RF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15024_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LB_0LE0LG_0RA1RG_1RD1RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RB_0RE0RG_0LA1LG_1LD1LB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15024_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LB_0LE0LG_1RD0RA_1RD0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RB_0RE0RG_1LD0LA_1LD0RF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15024_04 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LB_0RE0LG_---1LA_0RD1RB_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RB_0LE0RG_---1RA_0LD1LB_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15024_05 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LB_1LE0LG_0RF0RF_1RD1RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RB_1RE0RG_0LF0LF_1LD1LB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15024_06 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LB_1LE0LG_0RF0RF_1RG0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RB_1RE0RG_0LF0LF_1LG0RF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15024_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LB_1RE0LG_---0RA_0RD1RB_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RB_1LE0RG_---0LA_0LD1LB_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15024_08 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LB_1RE0LG_---1RC_0RD1RB_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RB_1LE0RG_---1LC_0LD1LB_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15024_09 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LD_0LE0RE_1LA1RB_0RG0LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RD_0RE0LE_1RA1LB_0LG0RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15024_10 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1RC_1RE0LC_---1RA_1LG1RG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15024_11 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0LD_0RB---_1RB0LB_0RG1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE0RD_0LB---_1LB0RB_0LG1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15024_12 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0LD_0RB---_1RB0LB_1RB1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE0RD_0LB---_1LB0RB_1LB1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15024_13 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0LD_0RB---_1RF0LB_1RB1LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE0RD_0LB---_1LF0RB_1LB1RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15024_14 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0LD_1LC1RF_1RD---_0LA1RG_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.
