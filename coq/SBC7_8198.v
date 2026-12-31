(* SBC7_8198.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8198) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8198_00 : ~halts (TM_from_str "1RB1LD_0RC1LG_1LD1RA_1RE1RF_---1LF_0RG0LA_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_8198_01 : ~halts (TM_from_str "1RB1LD_0RC1LG_1LD1RB_1LE0LE_0RB1LF_0LA---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_1RD1LB_1RE0RE_0LB1RF_0RA---_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8198_02 : ~halts (TM_from_str "1RB1LD_0RC1LG_1LD1RE_0LA0LF_0RF0LG_1RA0RB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8198_03 : ~halts (TM_from_str "1RB1LD_0RC1LG_1LD1RE_0LA1LE_0RF0RG_1RC0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8198_04 : ~halts (TM_from_str "1RB1LD_0RC1LG_1LD1RE_0LA1LF_1RF0LA_0RC0RB_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8198_05 : ~halts (TM_from_str "1RB1LD_0RC1LG_1LD1RE_0LA1RB_0RF0LA_0LA0RB_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8198_06 : ~halts (TM_from_str "1RB1LD_0RC1LG_1LD1RE_0LA1RE_0RF0LA_1LA0RB_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8198_07 : ~halts (TM_from_str "1RB1LD_0RC1LG_1LD1RE_0LE---_0RF1LF_0LA0RB_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8198_08 : ~halts (TM_from_str "1RB1LD_0RC1LG_1LD1RE_0LE---_0RF1LF_0LA0RB_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8198_09 : ~halts (TM_from_str "1RB1LD_0RC1LG_1LD1RF_0LE0RB_1RB0LB_0RD1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=1011 *)
Lemma sbc7_8198_10 : ~halts (TM_from_str "1RB1LD_0RC1LG_1RD0RF_1LE1LE_0LB1LF_0LA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_1LD0LF_1RE1RE_0RB1RF_0RA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8198_11 : ~halts (TM_from_str "1RB1LD_0RC1LG_1RD1LA_0RE0LF_1LF0RF_0LC0LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_1LD1RA_0LE0RF_1RF0LF_0RC0RB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=11 *)
Lemma sbc7_8198_12 : ~halts (TM_from_str "1RB1LD_0RC1LG_1RD1RB_1LE1LE_0LB1LF_0LA---_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_1LD1LB_1RE1RE_0RB1RF_0RA---_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8198_13 : ~halts (TM_from_str "1RB1LD_0RC1LG_1RD1RE_0LA0LB_0RF0LD_1RA0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8198_14 : ~halts (TM_from_str "1RB1LD_0RC1LG_1RD1RE_0LA1LA_0RF0LA_0LA0RB_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
