(* SBC7_2672.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2672) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2672_00 : ~halts (TM_from_str "1RB0LD_0RC1LG_0LD1RA_1RE1LF_1LF0RB_0LA0LA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2672_01 : ~halts (TM_from_str "1RB0LD_0RC1LG_0LD1RA_1RE1LF_1LF0RB_0LA0RD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2672_02 : ~halts (TM_from_str "1RB0LD_0RC1LG_0LD1RA_1RE1LF_1LF0RB_0RA0LA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2672_03 : ~halts (TM_from_str "1RB0LD_0RC1LG_0LD1RA_1RE1RF_1LF0RB_0LA0LA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2672_04 : ~halts (TM_from_str "1RB0LD_0RC1LG_0LD1RA_1RE1RF_1LF0RB_1LD0LA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_2672_05 : ~halts (TM_from_str "1RB0LD_0RC1LG_0LD1RD_0RE0LD_1LF1RA_0LA0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2672_06 : ~halts (TM_from_str "1RB0LD_0RC1LG_0LD1RF_1RE0LB_1LF0RB_1RB0LA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2672_07 : ~halts (TM_from_str "1RB0LD_0RC1LG_0LD1RF_1RE1LG_1LF---_0RG1RD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2672_08 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LB1RD_0RE1LF_1LF1RA_0LA---_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2672_09 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LB1RD_0RE1LF_1LF1RA_0LA0RB_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2672_10 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LB1RD_0RE1RF_1LF1RA_0LA---_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2672_11 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD---_0LE1LA_1LG1RF_1RA0RE_1RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2672_12 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0LE_0LE0RD_0RA1LF_0LA---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0RE_0RE0LD_0LA1RF_0RA---_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2672_13 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0LG_0LE---_1RB1LF_0LB1LA_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0RG_0RE---_1LB1RF_0RB1RA_0LA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2672_14 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0LG_0LE---_1RB1LF_0LB1LD_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0RG_0RE---_1LB1RF_0RB1RD_0LA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
