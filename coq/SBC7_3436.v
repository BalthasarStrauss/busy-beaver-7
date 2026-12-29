(* SBC7_3436.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3436) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3436_00 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD0RG_1LA0LF_1LF1LB_0LA1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RD_1LD0LG_1RA0RF_1RF1RB_0RA1LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_3436_01 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD0RG_1RE1RF_0LF0LB_1RG1LA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_3436_02 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD1LA_1RE0RA_1LF0LG_0RG0LC_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3436_03 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD1RA_0LA0RG_0RF0LB_1LD---_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3436_04 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD1RA_0LA0RG_0RF0LG_1LD---_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3436_05 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD1RA_0LA0RG_0RF1RD_1LD---_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3436_06 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD1RA_0LA0RG_1RF0LE_1LG---_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3436_07 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD1RA_0LA0RG_1RF1LD_1LG---_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3436_08 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD1RA_0LA0RG_1RF1RD_1LG---_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_3436_09 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD1RC_0LA1LG_1LF0RA_0RB0LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RD_1LD1LC_0RA1RG_1RF0LA_0LB0RD_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3436_10 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD1RE_0RE0LA_0RF0RG_1LA0RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3436_11 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD1RE_0RE0LA_0RF1RG_1LA0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3436_12 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD1RE_0RE0LA_0RF1RG_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3436_13 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD1RE_0RE0LB_0RF1RG_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3436_14 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD1RE_0RE0LC_0RF1RG_1LG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
