(* SBC7_6016.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6016) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6016_00 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RD0LD_1LA1LC_0RF0LB_1RC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6016_01 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RE0LD_1LC1RG_1LG0RF_1RB---_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6016_02 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RE0LD_1LC1RG_1LG1RF_0LG---_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_6016_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_---0LD_1LE1LA_0RD0LG_1RA0LG_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_6016_04 : ~halts (TM_from_str "1RB0RE_1LC1RF_---0LD_1LE1LA_1RB0LG_1RA1RE_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6016_05 : ~halts (TM_from_str "1RB0RE_1LC1RF_---0LD_1RE1LC_0LF1RA_0RA1LG_1RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6016_06 : ~halts (TM_from_str "1RB0RE_1LC1RF_---1LD_0LE1LD_1RE1RF_0RG0RA_1LG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6016_07 : ~halts (TM_from_str "1RB0RE_1LC1RF_---1RD_0LE1LD_1RE1RF_0RG0RA_1LG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6016_08 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1LE0LA_1LF1LF_0RB1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD0RC_1RE0RA_1RF1RF_0LB1LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6016_09 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1LE0LA_1LF1LG_0RB1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD0RC_1RE0RA_1RF1RG_0LB1LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6016_10 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1LE0LA_1LF1RB_0RB1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD0RC_1RE0RA_1RF1LB_0LB1LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6016_11 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1LE0LA_1LF1RF_0RB1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD0RC_1RE0RA_1RF1LF_0LB1LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6016_12 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1LE1LF_0LF0LG_0RA0LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD0RC_1RE1RF_0RF0RG_0LA0RB_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6016_13 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1LE1LF_0LF0LG_0RA0LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD0RC_1RE1RF_0RF0RG_0LA0RB_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6016_14 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1LE1LF_0LF0LG_0RA0LB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD0RC_1RE1RF_0RF0RG_0LA0RB_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.
