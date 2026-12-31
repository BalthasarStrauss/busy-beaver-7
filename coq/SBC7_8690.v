(* SBC7_8690.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8690) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8690_00 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LA1RF_1LE0RD_0LA0RB_0RE1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8690_01 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LA1RF_1LE0RD_0LA0RB_0RE1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8690_02 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LA1RF_1LE0RD_0LA0RB_0RE1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8690_03 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LA1RF_1LE0RD_0LA0RB_0RE1RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8690_04 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LA1RF_1RC0LA_0LA1RF_0RD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_8690_05 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD---_1LA0RF_1LD0RB_1RG1RB_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8690_06 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LE_0LA0RA_0RF1LF_1RB1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RE_0RA0LA_0LF1RF_1LB1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8690_07 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA---_0LB1RG_0RF1LG_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA---_0RB1LG_0LF1RG_0LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8690_08 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA---_0LB1RG_0RF1RG_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA---_0RB1LG_0LF1LG_0LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8690_09 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA---_0LB1RG_0RG0LF_0RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA---_0RB1LG_0LG0RF_0LE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8690_10 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA---_0LB1RG_0RG1LB_0RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA---_0RB1LG_0LG1RB_0LE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8690_11 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA0LF_0LB1RG_0RG---_0RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0RF_0RB1LG_0LG---_0LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8690_12 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA0LG_0LB0LG_0RA---_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0RG_0RB0RG_0LA---_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8690_13 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA0LG_0LB0RC_0RA---_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0RG_0RB0LC_0LA---_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8690_14 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA0LG_0LB0RF_0RA0LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA0RG_0RB0LF_0LA0RF_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
