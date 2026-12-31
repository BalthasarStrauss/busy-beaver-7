(* SBC7_9821.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9821) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9821_00 : ~halts (TM_from_str "1RB1LF_0RC0LD_1LD1RA_1LE0LC_1LB0LA_1LG0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RD_1RD1LA_1RE0RC_1RB0RA_1RG0RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9821_01 : ~halts (TM_from_str "1RB1LF_0RC0LD_1LD1RA_1LE0LC_1LB1RA_1LG0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RD_1RD1LA_1RE0RC_1RB1LA_1RG0RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9821_02 : ~halts (TM_from_str "1RB1LF_0RC0LD_1LD1RA_1LE0LC_1RA0LA_1LG0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RD_1RD1LA_1RE0RC_1LA0RA_1RG0RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9821_03 : ~halts (TM_from_str "1RB1LF_0RC0LD_1LD1RA_1LE0LC_1RA1RA_1LG0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RD_1RD1LA_1RE0RC_1LA1LA_1RG0RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9821_04 : ~halts (TM_from_str "1RB1LF_0RC0LD_1LD1RB_0LE0RA_1RB1LF_0LB1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RD_1RD1LB_0RE0LA_1LB1RF_0RB1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9821_05 : ~halts (TM_from_str "1RB1LF_0RC0LD_1LD1RF_0LE---_1RB0LB_0RG1RE_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9821_06 : ~halts (TM_from_str "1RB1LF_0RC0LD_1LD1RG_0RE---_0LC1LF_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9821_07 : ~halts (TM_from_str "1RB1LF_0RC0LD_1LD1RG_0RE---_0LC1LF_0LA0RB_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9821_08 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD---_1RE1LG_0LA0LG_0LC1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RD_1LD---_1LE1RG_0RA0RG_0RC1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9821_09 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD0RB_1LE1RA_---0RA_0LG0RB_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9821_10 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD0RB_1LE1RA_---0RA_0LG0RB_0LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9821_11 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD0RB_1LE1RA_---0RA_0LG0RB_0LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_9821_12 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD0RB_1LE1RA_---0RA_0LG0RB_0LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9821_13 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD0RB_1LE1RA_---0RA_0LG1RF_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9821_14 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD0RB_1LE1RA_---0RA_0LG1RG_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
