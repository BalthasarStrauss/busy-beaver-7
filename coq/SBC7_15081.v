(* SBC7_15081.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15081) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_15081_00 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LB---_0RA0LE_1RF1LG_1RD0LB_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [1;0] [0] [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=1 *)
Lemma sbc7_15081_01 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LB---_1LE0LE_1RF1LG_1RD0RA_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10010 d1=00010 d1a=- *)
Lemma sbc7_15081_02 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LB0RF_1RA0LE_0LB0LG_0RD---_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0RB0LF_1LA0RE_0RB0RG_0LD---_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [0] [0] [1;0;0;1;0] [0;0;0;1;0] [0;1;1;1;0] (@nil Sym) [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10010 d1=00010 d1a=- *)
Lemma sbc7_15081_03 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LB0RF_1RA0LE_0LB0LG_0RD---_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0RB0LF_1LA0RE_0RB0RG_0LD---_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [0] [0] [1;0;0;1;0] [0;0;0;1;0] [0;1;1;1;0] (@nil Sym) [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10010 d1=00010 d1a=- *)
Lemma sbc7_15081_04 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LB0RF_1RA0LE_0LB0LG_0RD---_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0RB0LF_1LA0RE_0RB0RG_0LD---_1RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [0] [0] [1;0;0;1;0] [0;0;0;1;0] [0;1;1;1;0] (@nil Sym) [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15081_05 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LD0RE_0LF1LC_---1LC_1RF1RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15081_06 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LD0RE_0LF1LC_---1RC_1RF1RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15081_07 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD---_0LE0RG_1RF0LG_1LA1LG_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD---_0RE0LG_1LF0RG_1RA1RG_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15081_08 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD0LG_1LE1LF_0LB0RC_0LA---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD0RG_1RE1RF_0RB0LC_0RA---_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15081_09 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD1LA_0LE1RC_0RF0LG_1LG1LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD1RA_0RE1LC_0LF0RG_1RG1RC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15081_10 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD1LA_1LE1RC_0LB0RG_0LE0RE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD1RA_1RE1LC_0RB0LG_0RE0LE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_15081_11 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB0LA_0LC1LE_0RA0LB_0LA1RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB0RA_0RC1RE_0LA0RB_0RA1LG_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15081_12 : ~halts (TM_from_str "1RB0RF_1RC1LD_1RD0LE_0LC1RG_0LF1LE_1RC1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15081_13 : ~halts (TM_from_str "1RB0RF_1RC1LD_1RD1RE_0RE0RD_1LF1RA_0LC0RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15081_14 : ~halts (TM_from_str "1RB0RF_1RC1LE_0LD0RE_0LF1LC_---1LC_1RF1RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.
