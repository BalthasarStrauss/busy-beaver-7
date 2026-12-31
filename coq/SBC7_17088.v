(* SBC7_17088.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17088) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_17088_00 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD0LB_1LC1RA_0RC0RF_1RA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1;1;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17088_01 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RF0LD_0RE0LA_0LF0RG_1RG1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_17088_02 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RF0LD_1LE0LF_1RA0RE_0LG1LC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_17088_03 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RF0LD_1LE0LF_1RA0RE_1LG1LC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_17088_04 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RF0LD_1LE0LF_1RA0RG_0LB1LC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17088_05 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RG0LD_1LE0RF_1LA0LB_1RG0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_1LG0RD_1RE0LF_1RA0RB_1LG0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_17088_06 : ~halts (TM_from_str "1RB1RE_1LC1RE_---0LD_1LA1RB_0LF0RE_1LG0RA_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LE_---0RD_1RA1LB_0RF0LE_1RG0LA_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [1] [0] [1;0] [0] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17088_07 : ~halts (TM_from_str "1RB1RE_1LC1RE_0LE0RD_0RG0LB_1RF1RB_0RB0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17088_08 : ~halts (TM_from_str "1RB1RE_1LC1RE_0RA0LD_0LE1LA_1RF0RG_1RC1RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17088_09 : ~halts (TM_from_str "1RB1RE_1LC1RE_0RA0LD_0LE1LA_1RF1LC_1RC0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17088_10 : ~halts (TM_from_str "1RB1RE_1LC1RE_0RA0LD_1LA---_0LF0LG_0LC0RA_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LE_0LA0RD_1RA---_0RF0RG_0RC0LA_1RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17088_11 : ~halts (TM_from_str "1RB1RE_1LC1RE_0RA0LD_1LA---_0LF0LG_0LC0RF_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LE_0LA0RD_1RA---_0RF0RG_0RC0LF_1RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17088_12 : ~halts (TM_from_str "1RB1RE_1LC1RE_0RA0LD_1LA---_0LF1LF_0LC0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LE_0LA0RD_1RA---_0RF1RF_0RC0LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17088_13 : ~halts (TM_from_str "1RB1RE_1LC1RE_0RA0LD_1LA---_0LF1LF_0LC0RG_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LE_0LA0RD_1RA---_0RF1RF_0RC0LG_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17088_14 : ~halts (TM_from_str "1RB1RE_1LC1RE_0RA0LD_1LA---_0LF1LG_0LC0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LE_0LA0RD_1RA---_0RF1RG_0RC0LA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
