(* SBC7_10344.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10344) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10344_00 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RG0LD_1LE1LA_1LF1LC_0LC---_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LG0RD_1RE1RA_1RF1RC_0RC---_0LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10344_01 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RG0LD_1LE1LA_1RB0LF_0LC1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LG0RD_1RE1RA_1LB0RF_0RC1LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10344_02 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RG0LD_1LE1LG_1LF0LF_0LC1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LG0RD_1RE1RG_1RF0RF_0RC1LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10344_03 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RG0LD_1LE1LG_1LF1LC_0LC---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LG0RD_1RE1RG_1RF1RC_0RC---_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10344_04 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RG0LD_1LE1LG_1RB0LF_0LC1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LG0RD_1RE1RG_1LB0RF_0RC1LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_10344_05 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LA1RD_0LB1LE_1RE0LF_1LD1LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RA1LD_0RB1RE_1LE0RF_1RD1RF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10344_06 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_0RE0LE_1LF1LA_1LB1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_0LE0RE_1RF1RA_1RB1LC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10344_07 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RB0LE_0LF0LG_0RB0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LB0RE_0RF0RG_0LB0RC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10344_08 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RB0LE_1LF---_1LB1RA_0RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LB0RE_1RF---_1RB1LA_0LB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10344_09 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RB0LE_1LF---_1LB1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LB0RE_1RF---_1RB1LC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10344_10 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RB0LE_1LF---_1LB1RC_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LB0RE_1RF---_1RB1LC_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10344_11 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RB0LE_1LF---_1LB1RC_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LB0RE_1RF---_1RB1LC_1LA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10344_12 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RB0LE_1LF---_1LB1RG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LB0RE_1RF---_1RB1LG_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10344_13 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RB0LE_1LF---_1RA1RC_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LB0RE_1RF---_1LA1LC_0LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10344_14 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RB0LE_1LF0LG_0RE1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LB0RE_1RF0RG_0LE1LC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
