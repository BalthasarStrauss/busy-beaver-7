(* SBC7_10402.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10402) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10402_00 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_0RE0RF_1RB1LF_0LG---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_0LE0LF_1LB1RF_0RG---_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10402_01 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_0RE1RF_1RB1LF_0LG---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_0LE1LF_1LB1RF_0RG---_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10402_02 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_1LE0RA_0LB0LF_---0RC_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_1RE0LA_0RB0RF_---0LC_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10402_03 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_1LE0RA_0LB1LF_---1RB_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_1RE0LA_0RB1RF_---1LB_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10402_04 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_1LE0RA_0LC0LF_---0RC_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_1RE0LA_0RC0RF_---0LC_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10402_05 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_1LE0RA_0LC1LF_---1RB_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_1RE0LA_0RC1RF_---1LB_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10402_06 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_1LE0RA_0RC0LF_---0RC_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_1RE0LA_0LC0RF_---0LC_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10402_07 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_1LE0RA_0RC1LF_---1RB_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_1RE0LA_0LC1RF_---1LB_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10402_08 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_1LE0RA_1LA0LF_---0RE_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_1RE0LA_1RA0RF_---0LE_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10402_09 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_1LE0RA_1LA1LF_---1RB_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_1RE0LA_1RA1RF_---1LB_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10402_10 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_1LE0RA_1LC0LF_---0RC_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_1RE0LA_1RC0RF_---0LC_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10402_11 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_1LE0RA_1LC0LF_---0RC_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_1RE0LA_1RC0RF_---0LC_0RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10402_12 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_1LE0RA_1LC1LF_---1RB_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_1RE0LA_1RC1RF_---1LB_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10402_13 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_1LE0RA_1LC1LF_---1RB_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_1RE0LA_1RC1RF_---1LB_0RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10402_14 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_1LE0RA_1LC1RF_---1LB_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_1RE0LA_1RC1LF_---1RB_0RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.
