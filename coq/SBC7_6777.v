(* SBC7_6777.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6777) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=00 d1=01 d1a=0111 *)
Lemma sbc7_6777_00 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LF0LD_0RE0LE_1LB0LD_1LA---_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0RF0RD_0LE0RE_1RB0RD_1RA---_1RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [0;1;1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6777_01 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RA0LD_1LE1LF_0LC0LC_1RA0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LA0RD_1RE1RF_0RC0RC_1LA0RE_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6777_02 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RF0LD_1LA1LE_---0LF_1LD0LC_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LF0RD_1RA1RE_---0RF_1RD0RC_0LG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6777_03 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RF0LD_1LA1LE_---0LF_1LD0LC_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LF0RD_1RA1RE_---0RF_1RD0RC_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6777_04 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RF0LD_1LA1LE_---0LF_1LD0LC_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LF0RD_1RA1RE_---0RF_1RD0RC_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6777_05 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RF0LD_1LA1LE_---0LF_1LD0LC_1RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LF0RD_1RA1RE_---0RF_1RD0RC_1LG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=00 d1=01 d1a=01 *)
Lemma sbc7_6777_06 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_0LE1LF_1RF---_0RB1LC_1LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_0RE1RF_1LF---_0LB1RC_1RG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C C (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0] [0;1] [1;1] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_6777_07 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LD_1RE1LC_0RB0LF_---1RB_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_6777_08 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LD_1RE1LC_0RB0LF_---1RB_1LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6777_09 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LE0LD_0RB1LC_1RF1LB_---0RB_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6777_10 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_1LE0RB_0RD---_1LD0LC_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_1RF0RD_1RE0LB_0LD---_1RD0RC_1LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6777_11 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_1LE0RB_1RD---_1LD0LC_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_1RF0RD_1RE0LB_1LD---_1RD0RC_1LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6777_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RB1LD_1RE0LD_1LC0RF_---1RA_0LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6777_13 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RB1RD_---0LE_0LF1LE_1RC1RF_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6777_14 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RF1LD_1RE0LD_1LC0RF_---1RA_0LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
