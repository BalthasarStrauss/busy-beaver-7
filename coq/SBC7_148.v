(* SBC7_148.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 148) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_148_00 : ~halts (TM_from_str "1RB0LB_0RC0LC_1LD1RG_0LE---_1RB1LF_0LA0RB_0RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_148_01 : ~halts (TM_from_str "1RB0LB_0RC0LD_0LD1LD_0RE---_1LF1RG_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_148_02 : ~halts (TM_from_str "1RB0LB_0RC0LD_0LD1LD_0RE---_1LF1RG_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_148_03 : ~halts (TM_from_str "1RB0LB_0RC0LD_0LD1RG_1RE---_1LF0RB_0RF0LA_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_148_04 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LA1RF_1LE0RD_0LA1LF_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0011 d1a=1 *)
Lemma sbc7_148_05 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LB1LD_1LE0RE_1RF1LC_---0RG_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RB1RD_1RE0LE_1LF1RC_---0LG_1LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_148_06 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RE_0LA1RF_0LF---_1RC0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_148_07 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LA_0LE0RA_1RB1LF_1RC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1RA_0RE0LA_1LB1RF_1LC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_148_08 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LE_0LA---_0RF0RE_0LD1RG_0RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_148_09 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LE_0LA1RE_0RF0RG_---1RC_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_148_10 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RA_0RE1LB_1RF1LF_0LA0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_148_11 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RB_0LE0RE_1RB1LF_1RG1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD1LB_0RE0LE_1LB1RF_1LG1LF_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_148_12 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RC_0LA1LE_0RE1RF_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_148_13 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_0LF---_0RG1RF_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_148_14 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_0RF0RD_0RG0RF_0LD1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
