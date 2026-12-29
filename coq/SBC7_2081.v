(* SBC7_2081.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2081) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1101 *)
Lemma sbc7_2081_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1LC_1RE0LB_1RF1RB_1LA1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1101 *)
Lemma sbc7_2081_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1LC_1RE0LB_1RF1RB_1RB1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=010110 d1=010010 d1a=01001 *)
Lemma sbc7_2081_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1LE_1RA1RG_0LF1RD_1LB0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0LD1RE_1LA1LG_0RF1LD_1RB0RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2081_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1LF_1LA0RG_1LF1RC_0LC1RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2081_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1LF_1LA0RG_1RF1RC_0LC1RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_2081_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1LF_1LE---_1RC1RA_1LF0LG_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0LD1RF_1RE---_1LC1LA_1RF0RG_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_2081_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1LF_1LE---_1RC1RA_1LF0LG_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0LD1RF_1RE---_1LC1LA_1RF0RG_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2081_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1LG_1LB0LC_---1RF_1RC0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2081_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1LG_1LB0LG_---1RF_1RC0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2081_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1LG_1LB1LB_---1RF_1RC0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2081_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1LG_1LC1LB_---1RF_1RC0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2081_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1RB_0LB---_1RF0LC_1RB0RG_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2081_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1RB_0LB---_1RF1RC_1RA0RG_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2081_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1RF_0LB0RE_1RF---_1RG0RC_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2081_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1RF_0LB1RD_1RF---_1RG0RC_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
