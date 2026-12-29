(* SBC7_5040.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5040) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5040_00 : ~halts (TM_from_str "1RB0RB_1RC1LC_1RD0RA_1RE0LF_1LB---_1LG0LF_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5040_01 : ~halts (TM_from_str "1RB0RB_1RC1LC_1RD0RA_1RE0LF_1LB---_1RA0LG_1LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5040_02 : ~halts (TM_from_str "1RB0RB_1RC1LD_0LB---_1RF1LE_0RE0LC_1RA0RG_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5040_03 : ~halts (TM_from_str "1RB0RB_1RC1LD_0LB0RG_1RE0LC_1RA0RF_0RE0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5040_04 : ~halts (TM_from_str "1RB0RB_1RC1LD_0LD0LF_1LF1RE_0RD0LA_0LB1RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0RD0RF_1RF1LE_0LD0RA_0RB1LG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5040_05 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD0LA_0LE1LB_0RF0LG_1LG---_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD0RA_0RE1RB_0LF0RG_1RG---_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5040_06 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD0LA_0LE1LB_1RF0LG_1LF0LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD0RA_0RE1RB_1LF0RG_1RF0RB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5040_07 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD0LA_0LE1LE_0RF0LG_1LG1RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD0RA_0RE1RE_0LF0RG_1RG1LC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5040_08 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD0LA_0LE1RC_0RF0LG_1LE1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD0RA_0RE1LC_0LF0RG_1RE1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5040_09 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD0LA_0LE1RC_0RF0LG_1LG---_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD0RA_0RE1LC_0LF0RG_1RG---_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5040_10 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD0LA_0LE1RC_1RF0LG_1LF0LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD0RA_0RE1LC_1LF0RG_1RF0RB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5040_11 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD0LA_1LE0LF_0LB0RG_0RB---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD0RA_1RE0RF_0RB0LG_0LB---_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5040_12 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD0LA_1LE1LB_0LB0RF_0LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD0RA_1RE1RB_0RB0LF_0RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5040_13 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD0LA_1LE1LB_0LB0RF_0LG0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD0RA_1RE1RB_0RB0LF_0RG0RF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5040_14 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD0LA_1LE1LB_0LB1RF_---0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD0RA_1RE1RB_0RB1LF_---0RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
