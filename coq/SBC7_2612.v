(* SBC7_2612.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2612) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_2612_00 : ~halts (TM_from_str "1RB0LD_0RC0RB_1RD1LC_1LE1RG_0RD0LF_1LA0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2612_01 : ~halts (TM_from_str "1RB0LD_0RC0RB_1RD1RF_1LE1RG_1RB1LF_0LD0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2612_02 : ~halts (TM_from_str "1RB0LD_0RC0RB_1RD1RF_1LE1RG_1RB1LF_1RE0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2612_03 : ~halts (TM_from_str "1RB0LD_0RC0RB_1RD1RG_0RE1LF_1LF1RC_0LA0LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_2612_04 : ~halts (TM_from_str "1RB0LD_0RC0RB_1RD1RG_1RE1LF_1LD---_0LA1LG_0LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [1;1;0;1;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111000 d1=111010 d1a=11101 *)
Lemma sbc7_2612_05 : ~halts (TM_from_str "1RB0LD_0RC0RB_1RD1RG_1RE1LF_1LD---_0LA1LG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1;1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_2612_06 : ~halts (TM_from_str "1RB0LD_0RC0RB_1RD1RG_1RE1LF_1LD---_0RF1LG_0LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [1;1;0;1;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_2612_07 : ~halts (TM_from_str "1RB0LD_0RC0RC_0RD---_1RE0LC_1LF1LG_1LA0LG_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LC_0LD---_1LE0RC_1RF1RG_1RA0RG_0RF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2612_08 : ~halts (TM_from_str "1RB0LD_0RC0RC_0RD1LG_1LE1RF_0LF0RA_1RC1RD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2612_09 : ~halts (TM_from_str "1RB0LD_0RC0RC_1LD0RE_1LE---_0LG1RF_0RB0LA_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LC_1RD0LE_1RE---_0RG1LF_0LB0RA_1LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2612_10 : ~halts (TM_from_str "1RB0LD_0RC0RC_1LD0RF_0LE1RB_0RA1LF_0LA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LC_1RD0LF_0RE1LB_0LA1RF_0RA1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2612_11 : ~halts (TM_from_str "1RB0LD_0RC0RC_1LD0RF_0LE1RG_0RF1LC_1LA0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LC_1RD0LF_0RE1LG_0LF1RC_1RA0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2612_12 : ~halts (TM_from_str "1RB0LD_0RC0RC_1LD0RF_0LE1RG_0RF1LC_1LA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LC_1RD0LF_0RE1LG_0LF1RC_1RA0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2612_13 : ~halts (TM_from_str "1RB0LD_0RC0RC_1LD0RF_0LE1RG_0RF1LC_1LA1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LC_1RD0LF_0RE1LG_0LF1RC_1RA1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2612_14 : ~halts (TM_from_str "1RB0LD_0RC0RC_1LD0RF_0LE1RG_0RF1LC_1LA1RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LC_1RD0LF_0RE1LG_0LF1RC_1RA1LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
