(* SBC7_5694.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5694) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_5694_00 : ~halts (TM_from_str "1RB0RD_1RC1LC_0LD0RB_1RD1LE_1LC1RF_0RG0RE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_5694_01 : ~halts (TM_from_str "1RB0RD_1RC1LC_1LA0LE_0LC1RE_0LA1RF_0RG---_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5694_02 : ~halts (TM_from_str "1RB0RD_1RC1LD_0LB---_0RF0LE_1RF0LF_0RG0LA_1LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_5694_03 : ~halts (TM_from_str "1RB0RD_1RC1LD_0LB1RF_1RE1LC_---0RF_0RC0RG_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;1;0;1;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5694_04 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD0LE_1LE1RF_0LB1RG_0RD1LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD0RE_1RE1LF_0RB1LG_0LD1RA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5694_05 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD1LA_0LE1LE_0RF0LG_1LG1RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD1RA_0RE1RE_0LF0RG_1RG1LC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5694_06 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD1LA_0LE1RC_0RF0LG_1LE1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD1RA_0RE1LC_0LF0RG_1RE1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5694_07 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD1LA_0LE1RC_0RF0LG_1LG---_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD1RA_0RE1LC_0LF0RG_1RG---_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5694_08 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD1LA_0LE1RC_1RF0LG_1LF0LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD1RA_0RE1LC_1LF0RG_1RF0RB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5694_09 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD1LA_1LE0LF_0LB0RF_0RB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD1RA_1RE0RF_0RB0LF_0LB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5694_10 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD1LA_1LE0LF_0LB1RG_0RB---_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD1RA_1RE0RF_0RB1LG_0LB---_0RG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5694_11 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD1LA_1LE0LF_0LB1RG_0RB0LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD1RA_1RE0RF_0RB1LG_0LB0RE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5694_12 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD1LA_1LE1RC_0LB0LF_0RF0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD1RA_1RE1LC_0RB0RF_0LF0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5694_13 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD1LA_1LE1RC_0LB0RF_---0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD1RA_1RE1LC_0RB0LF_---0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5694_14 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD1LA_1LE1RC_0LB0RF_0LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD1RA_1RE1LC_0RB0LF_0RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
