(* SBC7_10100.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10100) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10100_00 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD1RD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10100_01 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD1RD_1RE0RB_0LA0LA_0LC1LA_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10100_02 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD---_1LE0RE_0LB1LC_1LD0RG_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD---_1RE0LE_0RB1RC_1RD0LG_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10100_03 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD---_1LE1RD_1LB0RG_0LB0LG_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD---_1RE1LD_1RB0LG_0RB0RG_1RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_10100_04 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD---_1LE1RE_0LB0RE_1LG0LE_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD---_1RE1LE_0RB0LE_1RG0RE_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10100_05 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD---_1RE0LE_0LB0RE_1LG1LE_1LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD---_1LE0RE_0RB0LE_1RG1RE_1RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10100_06 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD0LG_1LE0RE_0LB1LC_1LD1RC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD0RG_1RE0LE_0RB1RC_1RD1LC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10100_07 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD0LG_1LE1RC_0LB---_1LD0RC_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD0RG_1RE1LC_0RB---_1RD0LC_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_10100_08 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD0RE_1LB0RG_1LD1RD_0LB0LD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD0LE_1RB0LG_1RD1LD_0RB0RD_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10100_09 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD1LC_0RE0LC_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD1RC_0LE0RC_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10100_10 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD1LC_0RE0RE_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD1RC_0LE0LE_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10100_11 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD1LC_1LC0RE_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD1RC_1RC0LE_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10100_12 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD1LD_0RE0LC_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD1RD_0LE0RC_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10100_13 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD1LD_0RE0RC_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD1RD_0LE0LC_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10100_14 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD1LD_0RE0RE_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD1RD_0LE0LE_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
