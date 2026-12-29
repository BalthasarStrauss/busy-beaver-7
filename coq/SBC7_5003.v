(* SBC7_5003.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5003) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5003_00 : ~halts (TM_from_str "1RB0RB_1LC0RB_0RF0LD_1LE---_1RA0LG_1LD1RB_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LB_0LF0RD_1RE---_1LA0RG_1RD1LB_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5003_01 : ~halts (TM_from_str "1RB0RB_1LC0RB_0RG0LD_1LE---_1RF0LF_0LC0RA_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LB_0LG0RD_1RE---_1LF0RF_0RC0LA_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5003_02 : ~halts (TM_from_str "1RB0RB_1LC0RB_1RE0LD_0RC1LF_1LD1RB_0LA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LB_1LE0RD_0LC1RF_1RD1LB_0RA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5003_03 : ~halts (TM_from_str "1RB0RB_1LC0RC_0LD0RC_1RE1LF_0RB0LC_0LE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LC_0RD0LC_1LE1RF_0LB0RC_0RE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5003_04 : ~halts (TM_from_str "1RB0RB_1LC0RC_0LE1RD_0RB0LC_1RD1LF_0LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LC_0RE1LD_0LB0RC_1LD1RF_0RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100111 d1=111111 d1a=1111 *)
Lemma sbc7_5003_05 : ~halts (TM_from_str "1RB0RB_1LC0RC_0RG1LD_1LE0LB_1LF---_1RA1RF_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5003_06 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LF0RD_1LF0LE_0LD---_1RA0RG_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LC_1RF0LD_1RF0RE_0RD---_1LA0LG_1RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5003_07 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LF0RD_1LF0LE_0LD0LG_1RA0RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LC_1RF0LD_1RF0RE_0RD0RG_1LA0LE_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5003_08 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LG1RD_0RB0LE_1LB0LF_1LG---_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LC_1RG1LD_0LB0RE_1RB0RF_1RG---_1LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_5003_09 : ~halts (TM_from_str "1RB0RB_1LC0RC_1RB1RD_1RA1LE_1LG1RF_---0RE_0LD0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_5003_10 : ~halts (TM_from_str "1RB0RB_1LC0RC_1RB1RD_1RA1LE_1LG1RF_---1RE_0LD0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5003_11 : ~halts (TM_from_str "1RB0RB_1LC0RD_---0LD_1LE1RA_0LF1LE_1RG0LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5003_12 : ~halts (TM_from_str "1RB0RB_1LC0RD_---0LD_1LE1RA_0LF1LE_1RG0LG_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5003_13 : ~halts (TM_from_str "1RB0RB_1LC0RD_---0LD_1LE1RA_0LF1LE_1RG1LG_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5003_14 : ~halts (TM_from_str "1RB0RB_1LC0RD_---0LD_1RE1RA_1RF0LG_0LE1RD_1LE1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
