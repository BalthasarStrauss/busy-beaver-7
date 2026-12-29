(* SBC7_3550.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3550) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3550_00 : ~halts (TM_from_str "1RB0LE_1LC0RC_0LG1RD_0RB0LA_0RF---_1LE0LC_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0RG1LD_0LB0RA_0LF---_1RE0RC_1LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3550_01 : ~halts (TM_from_str "1RB0LE_1LC0RC_0LG1RD_0RB0LA_1RF---_0LF0LG_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0RG1LD_0LB0RA_1LF---_0RF0RG_1LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3550_02 : ~halts (TM_from_str "1RB0LE_1LC0RC_0LG1RD_0RB0LE_0LG1LF_0RA---_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0RG1LD_0LB0RE_0RG1RF_0LA---_1LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3550_03 : ~halts (TM_from_str "1RB0LE_1LC0RC_0LG1RD_0RB1LA_0RE0LF_0LC---_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0RG1LD_0LB1RA_0LE0RF_0RC---_1LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3550_04 : ~halts (TM_from_str "1RB0LE_1LC0RC_0LG1RD_0RB1LE_0LF0RA_0LG---_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0RG1LD_0LB1RE_0RF0LA_0RG---_1LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3550_05 : ~halts (TM_from_str "1RB0LE_1LC0RC_0LG1RD_0RB1LE_0LG1RF_---0LA_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0RG1LD_0LB1RE_0RG1LF_---0RA_1LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3550_06 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RA0LD_1LC0RA_1LF---_0RF1RG_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3550_07 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RA0LD_1LE---_0RF0LG_1LA1RF_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0LA0RD_1RE---_0LF0RG_1RA1LF_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3550_08 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RA0LD_1LE---_1RF0LG_0RC0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0LA0RD_1RE---_1LF0RG_0LC0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3550_09 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RA0LD_1LE---_1RF0LG_0RC1LE_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0LA0RD_1RE---_1LF0RG_0LC1RE_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3550_10 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RA0LD_1LE---_1RF0LG_1RG0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0LA0RD_1RE---_1LF0RG_1LG0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3550_11 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RA0LD_1LE---_1RF0LG_1RG1LE_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0LA0RD_1RE---_1LF0RG_1LG1RE_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3550_12 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RA0LD_1LE---_1RF0LG_1RG1LE_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0LA0RD_1RE---_1LF0RG_1LG1RE_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_3550_13 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RD1LC_1RE1RA_1RG1LF_0LC1LA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=101110 d1a=- *)
Lemma sbc7_3550_14 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RE0LD_1LC0LD_1RF1RE_0RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;0;0;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
