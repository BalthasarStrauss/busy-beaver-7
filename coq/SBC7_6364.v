(* SBC7_6364.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6364) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6364_00 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_1LF0RE_1RA0LB_0RD---_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6364_01 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_1LF0RE_1RA1LG_0RD---_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6364_02 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_1LF0RE_1RA1RF_0RD0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6364_03 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_1LF0RE_1RA1RF_0RD1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6364_04 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LC_1LD0RE_1RA0LB_0RB---_0RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_6364_05 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RF0LD_0LE0RC_1LB---_0LG0RD_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_1LF0RD_0RE0LC_1RB---_0RG0LD_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6364_06 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_1LE1LG_1LA0LC_0RG0LF_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_---0RD_1RE1RG_1RA0RC_0LG0RF_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6364_07 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_1LE1LG_1LA0LC_0RG0LF_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_---0RD_1RE1RG_1RA0RC_0LG0RF_1RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6364_08 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_1LE1LG_1LA0LC_0RG1LA_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_---0RD_1RE1RG_1RA0RC_0LG1RA_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_6364_09 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_1LE1LG_1LA0LC_0RG1LA_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_---0RD_1RE1RG_1RA0RC_0LG1RA_1RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;1;1;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6364_10 : ~halts (TM_from_str "1RB0RF_1LC1RA_---1LD_1RE0LA_1LA0RB_0LG0RE_1RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6364_11 : ~halts (TM_from_str "1RB0RF_1LC1RA_---1LD_1RE0LA_1LA0RB_1LG0RE_1RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6364_12 : ~halts (TM_from_str "1RB0RF_1LC1RA_---1LD_1RE0LD_1LC0RB_0LF0RG_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6364_13 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LA0LD_1LE1LG_1LA0LC_0RE1RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0RA0RD_1RE1RG_1RA0RC_0LE1LA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6364_14 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD1LD_1RC1LE_0LF0LC_0RG0LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD1RD_1LC1RE_0RF0RC_0LG0RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.
