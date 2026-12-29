(* SBC7_5734.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5734) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5734_00 : ~halts (TM_from_str "1RB0RE_0LC0LD_1LD0RD_1LA1RE_0RC0LF_1LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RD_1RD0LD_1RA1LE_0LC0RF_1RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_5734_01 : ~halts (TM_from_str "1RB0RE_0LC0LD_1LE0RD_1LA1LB_0RF0LG_1RA1RF_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5734_02 : ~halts (TM_from_str "1RB0RE_0LC0LD_1LF1RD_1RE0RB_0RC1LG_0LD1RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5734_03 : ~halts (TM_from_str "1RB0RE_0LC0LD_1RA1LA_1LB1LC_1RF0LA_0RD0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5734_04 : ~halts (TM_from_str "1RB0RE_0LC0LD_1RA1LD_1LE1LG_0LF1LC_0RC---_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RD_1LA1RD_1RE1RG_0RF1RC_0LC---_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5734_05 : ~halts (TM_from_str "1RB0RE_0LC0LD_1RE1LD_0LC1RB_0RF1LG_1LB1RC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5734_06 : ~halts (TM_from_str "1RB0RE_0LC0LD_1RE1LD_0LC1RB_0RF1LG_1LD1RC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5734_07 : ~halts (TM_from_str "1RB0RE_0LC0LE_0LD1LB_0RE0LA_1RF1LC_0RA0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RE_0RD1RB_0LE0RA_1LF1RC_0LA0LG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5734_08 : ~halts (TM_from_str "1RB0RE_0LC0LE_0LD1LB_0RE0LA_1RF1LC_0RA1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RE_0RD1RB_0LE0RA_1LF1RC_0LA1LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5734_09 : ~halts (TM_from_str "1RB0RE_0LC0LE_0LD1LB_0RE0LA_1RF1LG_0RA1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RE_0RD1RB_0LE0RA_1LF1RG_0LA1LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5734_10 : ~halts (TM_from_str "1RB0RE_0LC0LE_0LD1LB_0RE0LG_1RF1LC_0RA1RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RE_0RD1RB_0LE0RG_1LF1RC_0LA1LB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5734_11 : ~halts (TM_from_str "1RB0RE_0LC0LE_0LD1LB_0RE0LG_1RF1LC_0RA1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RE_0RD1RB_0LE0RG_1LF1RC_0LA1LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5734_12 : ~halts (TM_from_str "1RB0RE_0LC0LE_0LD1LB_1RA0LA_1RF1LC_0RA1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RE_0RD1RB_1LA0RA_1LF1RC_0LA1LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5734_13 : ~halts (TM_from_str "1RB0RE_0LC0LE_0LD1LB_1RA0LA_1RF1LG_0RA1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RE_0RD1RB_1LA0RA_1LF1RG_0LA1LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5734_14 : ~halts (TM_from_str "1RB0RE_0LC0LE_0LD1LB_1RA0LG_1RF1LC_0RA1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RE_0RD1RB_1LA0RG_1LF1RC_0LA1LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.
