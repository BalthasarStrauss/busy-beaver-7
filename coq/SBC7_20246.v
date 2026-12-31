(* SBC7_20246.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20246) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20246_00 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE0LD_1LB0RG_1LE0RA_1LC1LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE0RD_1RB0LG_1RE0LA_1RC1RD_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20246_01 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE0LD_1LB1RE_1LE0RA_1LC1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE0RD_1RB1LE_1RE0LA_1RC1RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20246_02 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE0LD_1LB1RG_1LE0RA_1LC1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE0RD_1RB1LG_1RE0LA_1RC1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20246_03 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE0LD_1LB1RG_1LE0RA_1LC1LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE0RD_1RB1LG_1RE0LA_1RC1RD_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20246_04 : ~halts (TM_from_str "1RB1RE_1LC1LG_0RA0LD_0RC---_1RF0RC_1LB0LA_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RG_0LA0RD_0LC---_1LF0LC_1RB0RA_1RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20246_05 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LF0LD_0RE---_1LC0RA_1RG1LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RG_1RF0RD_0LE---_1RC0LA_1LG1RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_20246_06 : ~halts (TM_from_str "1RB1RE_1LC1LG_1RA0LD_0RC1LF_0RD---_1RF0LG_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;0] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20246_07 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LD0RD_0LE0LB_1RF1RA_0RG---_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20246_08 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RB0LD_1LC1RB_0RC0RF_1RE0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20246_09 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RB0LD_1LC1RD_0RC0RF_1RE0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=111111 d1a=111 *)
Lemma sbc7_20246_10 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RD0LD_1LB1RB_---0RF_1LF0RG_0LG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1;1;1] [1] [0;0;0;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_20246_11 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LB_1RA---_0LC0RF_1RG0RG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [0] [0] [1] [0] [1;0;0;0] [1;0;1;1] [1;1;0;1] [1;0;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20246_12 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD1LC_0LE0LG_0RF0LG_1RA---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD1RC_0RE0RG_0LF0RG_1LA---_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D C [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20246_13 : ~halts (TM_from_str "1RB1RE_1LC1RB_1RD0LB_1RF0RE_0LC0LG_0RA0RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20246_14 : ~halts (TM_from_str "1RB1RE_1LC1RC_0RA0LD_1LE1LF_1RB0RG_1RA0LD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
