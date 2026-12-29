(* SBC7_7432.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7432) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7432_00 : ~halts (TM_from_str "1RB1LC_0LC0LE_1LE1RD_0RC0LF_0LA0RD_1LG0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RE_1RE1LD_0LC0RF_0RA0LD_1RG0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7432_01 : ~halts (TM_from_str "1RB1LC_0LC0LE_1LE1RD_0RC0LF_0LA1RG_---0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RE_1RE1LD_0LC0RF_0RA1LG_---0LA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7432_02 : ~halts (TM_from_str "1RB1LC_0LC0LE_1LE1RD_0RC0LF_0LA1RG_---0RG_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RE_1RE1LD_0LC0RF_0RA1LG_---0LG_1RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7432_03 : ~halts (TM_from_str "1RB1LC_0LC0LE_1LE1RD_0RC0LF_0LA1RG_0RE0RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RE_1RE1LD_0LC0RF_0RA1LG_0LE0LF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7432_04 : ~halts (TM_from_str "1RB1LC_0LC0LE_1LE1RD_0RC0LF_0LA1RG_1LD0RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RE_1RE1LD_0LC0RF_0RA1LG_1RD0LF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7432_05 : ~halts (TM_from_str "1RB1LC_0LC0LE_1LE1RD_0RC0LF_0LA1RG_1RB0RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RE_1RE1LD_0LC0RF_0RA1LG_1LB0LF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7432_06 : ~halts (TM_from_str "1RB1LC_0LC0LE_1LE1RD_0RC0LF_0LA1RG_1RD0RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RE_1RE1LD_0LC0RF_0RA1LG_1LD0LF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7432_07 : ~halts (TM_from_str "1RB1LC_0LC0LE_1LE1RD_0RC0RF_0LA1RG_0LF0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RE_1RE1LD_0LC0LF_0RA1LG_0RF0LA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7432_08 : ~halts (TM_from_str "1RB1LC_0LC0LE_1LE1RD_0RC1LF_0LA1RG_---0RC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RE_1RE1LD_0LC1RF_0RA1LG_---0LC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7432_09 : ~halts (TM_from_str "1RB1LC_0LC0LE_1LE1RD_0RC1LF_0LA1RG_0LA0RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RE_1RE1LD_0LC1RF_0RA1LG_0RA0LF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7432_10 : ~halts (TM_from_str "1RB1LC_0LC0LE_1LE1RD_0RC1LF_0LA1RG_0LB0RC_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RE_1RE1LD_0LC1RF_0RA1LG_0RB0LC_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7432_11 : ~halts (TM_from_str "1RB1LC_0LC0LE_1LE1RD_0RC1LF_0LA1RG_0RD0LF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RE_1RE1LD_0LC1RF_0RA1LG_0LD0RF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_7432_12 : ~halts (TM_from_str "1RB1LC_0LC0LE_1RD1LD_1RE0RB_1LG1RF_0RD1LD_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_7432_13 : ~halts (TM_from_str "1RB1LC_0LC0LE_1RD1LD_1RE0RB_1LG1RF_0RD1RB_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7432_14 : ~halts (TM_from_str "1RB1LC_0LC0LF_0LA1RD_0RE0LA_1LC1RA_0RE0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
