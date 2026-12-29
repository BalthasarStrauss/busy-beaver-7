(* SBC7_5619.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5619) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_5619_00 : ~halts (TM_from_str "1RB0RD_1LC0RB_1RC1RD_0RA1RE_0LF0LD_1LC1LG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5619_01 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LB1RA_1LE---_1LF1RF_1RB0RG_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5619_02 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LB1RA_1LE0LD_1LA1RF_0RG0RF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5619_03 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LD0RC_1RE1LF_0RB0LC_0LE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0RD0LC_1LE1RF_0LB0RC_0RE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5619_04 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LE0RA_1LB1LA_1LF---_1LG0RG_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0RE0LA_1RB1RA_1RF---_1RG0LG_0LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5619_05 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LE0RA_1LB1LA_1LF---_1LG0RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0RE0LA_1RB1RA_1RF---_1RG0LG_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5619_06 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LE0RA_1LB1LA_1LF---_1LG0RG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0RE0LA_1RB1RA_1RF---_1RG0LG_1LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5619_07 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LE0RA_1LB1LG_1LF---_1LG0RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0RE0LA_1RB1RG_1RF---_1RG0LG_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5619_08 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LE1LD_0RB---_1RD1LF_0LG0RA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0RE1RD_0LB---_1LD1RF_0RG0LA_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5619_09 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LE1LD_0RB---_1RF1LG_0RB0LC_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0RE1RD_0LB---_1LF1RG_0LB0RC_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5619_10 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LE1RD_1LA0RB_1RB1LF_0LG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0RE1LD_1RA0LB_1LB1RF_0RG---_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5619_11 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LF0LD_0RE0LD_1RC1RG_1RD1LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5619_12 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LF0LD_0RE1RC_1RC1RG_1RD1LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5619_13 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LF1RA_0RE---_0RC1LG_0LG1RA_1RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5619_14 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LF1RD_0LE0LA_0LC1LG_1RG1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0RF1LD_0RE0RA_0RC1RG_1LG1RB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
