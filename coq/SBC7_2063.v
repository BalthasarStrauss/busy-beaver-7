(* SBC7_2063.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2063) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2063_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0RD_0LE0RA_0RA1LF_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD0LD_0RE0LA_0LA1RF_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2063_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0RD_0LE0RD_0RA1LF_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD0LD_0RE0LD_0LA1RF_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2063_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LB_0LE0RA_0RA1LF_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD1RB_0RE0LA_0LA1RF_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2063_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LB_0LE0RA_0RA1LF_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD1RB_0RE0LA_0LA1RF_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2063_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LB_0LE0RD_0RA1LF_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD1RB_0RE0LD_0LA1RF_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2063_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LB_0LE0RD_0RA1LF_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD1RB_0RE0LD_0LA1RF_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111110 d1a=1111 *)
Lemma sbc7_2063_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LB_1RE1LG_0RA1RF_0LC0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_2063_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LB_1RE1LG_0RA1RF_1RG0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_2063_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LE_0RE0RG_0LF0LC_1RA1RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_2063_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LE_0RE0RG_0LF0LC_1RA1RF_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_2063_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LE_0RE1RG_0LF0LC_1RA1RF_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_2063_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LE_0RE1RG_0LF0LC_1RA1RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2063_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LF_0RE1LD_1RG1RA_0LC1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2063_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LF_0RE1LD_1RG1RA_0LC1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2063_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LF_0RE1LG_1RF1RC_0LC1RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
