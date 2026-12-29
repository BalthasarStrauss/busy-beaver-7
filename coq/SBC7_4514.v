(* SBC7_4514.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4514) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_4514_00 : ~halts (TM_from_str "1RB0LG_1LC1RG_---1LD_1RD1LE_0LA0LF_1RG1LB_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LG_---1RD_1LD1RE_0RA0RF_1LG1RB_0LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4514_01 : ~halts (TM_from_str "1RB0LG_1LC1RG_0LD0RD_1RG1LE_1RF1RE_---1LA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LG_0RD0LD_1LG1RE_1LF1LE_---1RA_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4514_02 : ~halts (TM_from_str "1RB0LG_1LC1RG_0RA0LD_0LE0RE_1LF0RC_1RE0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LG_0LA0RD_0RE0LE_1RF0LC_1LE0RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4514_03 : ~halts (TM_from_str "1RB0LG_1LC1RG_1LF0RD_0RB0LE_1LC---_1RA0RD_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4514_04 : ~halts (TM_from_str "1RB0LG_1LC1RG_1RD0LB_0LA0RE_1RF1RA_0RD0RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4514_05 : ~halts (TM_from_str "1RB0LG_1LC1RG_1RD0LB_0LA0RE_1RF1RD_0RD0RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4514_06 : ~halts (TM_from_str "1RB0LG_1LC1RG_1RD0LB_0LA0RE_1RF1RG_0RD0RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4514_07 : ~halts (TM_from_str "1RB0LG_1LC1RG_1RE0RD_0RA0RB_---0LF_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4514_08 : ~halts (TM_from_str "1RB0LG_1LC1RG_1RE0RD_1RG0RB_---0LF_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4514_09 : ~halts (TM_from_str "1RB0LG_1RC---_0LD0RA_1RF1LE_1LC1LD_0RE0LG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0RD0LA_1LF1RE_1RC1RD_0LE0RG_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4514_10 : ~halts (TM_from_str "1RB0LG_1RC---_0LD0RA_1RF1LE_1LC1RF_0RE0LG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0RD0LA_1LF1RE_1RC1LF_0LE0RG_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4514_11 : ~halts (TM_from_str "1RB0LG_1RC---_0LD0RA_1RF1LE_1LC1RF_0RE1LG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0RD0LA_1LF1RE_1RC1LF_0LE1RG_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_4514_12 : ~halts (TM_from_str "1RB0LG_1RC---_0LD0RB_0LA0RE_0RF0RE_1LC1RA_0LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_4514_13 : ~halts (TM_from_str "1RB0LG_1RC---_0LD0RB_0LA0RE_0RF0RG_1LC1RA_0LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_4514_14 : ~halts (TM_from_str "1RB0LG_1RC---_0LD0RB_0LA0RE_0RF1RC_1LC1RA_0LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
