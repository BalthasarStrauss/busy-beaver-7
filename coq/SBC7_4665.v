(* SBC7_4665.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4665) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_4665_00 : ~halts (TM_from_str "1RB0RA_0RC1RD_0LD1LF_1LE1LG_1LF0LB_0LA0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LD_0RD1RF_1RE1RG_1RF0RB_0RA0RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_4665_01 : ~halts (TM_from_str "1RB0RA_0RC1RD_0RD---_0LE0RD_1LF0LF_1LG0LC_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LD_0LD---_0RE0LD_1RF0RF_1RG0RC_1LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_4665_02 : ~halts (TM_from_str "1RB0RA_0RC1RD_0RD---_0LE0RD_1LF0LF_1LG0LE_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LD_0LD---_0RE0LD_1RF0RF_1RG0RE_1LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4665_03 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LA1LG_1LE1RB_1LC0LF_---0RD_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LD_1RA1RG_1RE1LB_1RC0RF_---0LD_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_4665_04 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LA1LG_1LE1RB_1LC1LF_---1LC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LD_1RA1RG_1RE1LB_1RC1RF_---1RC_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_4665_05 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LB0LD_1LE0RF_1RA1LC_1RA0RG_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_4665_06 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LB0LD_1LE0RF_1RA1LC_1RA1RG_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_4665_07 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LB0LD_1LE0RG_0RF1LC_---1LG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_4665_08 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LB0LD_1LE0RG_0RF1LC_---1LG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_4665_09 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LB0LD_1LE0RG_1RF1LC_---0RA_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_4665_10 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LB0LD_1LE0RG_1RF1LC_---0RA_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4665_11 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LD---_0RE0RG_0LB0LF_1LG0RA_1RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=101011 d1a=101 *)
Lemma sbc7_4665_12 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LD1LG_1LE1LA_0LF0RF_0RA0LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LD_1RD1RG_1RE1RA_0RF0LF_0LA0RC_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4665_13 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LD1RB_0LE0RD_0RA1LF_0LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LD_1RD1LB_0RE0LD_0LA1RF_0RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4665_14 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LD1RB_0LE1LE_0RA1LF_0LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LD_1RD1LB_0RE1RE_0LA1RF_0RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
