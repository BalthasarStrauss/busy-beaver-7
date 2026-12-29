(* SBC7_7704.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7704) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_7704_00 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD---_0RF0LB_1LB1LF_1RG0RB_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RE_1LD---_0LF0RB_1RB1RF_1LG0LB_1RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_7704_01 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD---_0RF0LB_1LB1LF_1RG0RG_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RE_1LD---_0LF0RB_1RB1RF_1LG0LG_1RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7704_02 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD---_0RF0LB_1LB1LF_1RG1LF_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RE_1LD---_0LF0RB_1RB1RF_1LG1RF_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7704_03 : ~halts (TM_from_str "1RB1LC_1LA0LF_0LD1LB_1RE0LG_0RF---_1LG0RC_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_0RD1RB_1LE0RG_0LF---_1RG0LC_0RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7704_04 : ~halts (TM_from_str "1RB1LC_1LA0LF_0RD---_1LE0RE_0LG0RB_0LE1LC_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_0LD---_1RE0LE_0RG0LB_0RE1RC_1LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7704_05 : ~halts (TM_from_str "1RB1LC_1LA0LF_0RD---_1RG1LE_1LF0RF_0LD0LC_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_0LD---_1LG1RE_1RF0LF_0RD0RC_0LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7704_06 : ~halts (TM_from_str "1RB1LC_1LA0LF_0RD1LD_0RG0LE_1LB---_0LA1RD_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_0LD1RD_0LG0RE_1RB---_0RA1LD_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7704_07 : ~halts (TM_from_str "1RB1LC_1LA0LF_0RD1LD_0RG0LE_1LB---_0LA1RD_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_0LD1RD_0LG0RE_1RB---_0RA1LD_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_7704_08 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD1LB_1RE0LG_1RC1RB_---0RD_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD1RB_1LE0RG_1LC1LB_---0LD_1RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_7704_09 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD1LB_1RE0LG_1RC1RB_---0RD_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD1RB_1LE0RG_1LC1LB_---0LD_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_7704_10 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD1LB_1RE0LG_1RC1RB_---0RD_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD1RB_1LE0RG_1LC1LB_---0LD_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_7704_11 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD1LB_1RE0LG_1RC1RB_---0RD_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD1RB_1LE0RG_1LC1LB_---0LD_1RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7704_12 : ~halts (TM_from_str "1RB1LC_1LA0LF_1RD1LD_0RG0LE_---1LB_0LA1RD_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1LD1RD_0LG0RE_---1RB_0RA1LD_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7704_13 : ~halts (TM_from_str "1RB1LC_1LA0LG_0LD0RA_1LE---_1LF0RF_1RG0LC_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RG_0RD0LA_1RE---_1RF0LF_1LG0RC_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7704_14 : ~halts (TM_from_str "1RB1LC_1LA0LG_0RD0LB_1LE0RE_0LF1RC_1RC1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RG_0LD0RB_1RE0LE_0RF1LC_1LC1RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
