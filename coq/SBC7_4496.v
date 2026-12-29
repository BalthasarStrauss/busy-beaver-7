(* SBC7_4496.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4496) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4496_00 : ~halts (TM_from_str "1RB0LG_1LC1RE_---0LD_1LA0LG_1RF0LG_1RG0RA_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4496_01 : ~halts (TM_from_str "1RB0LG_1LC1RE_---0LD_1LA0LG_1RF1RF_1RG0RA_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4496_02 : ~halts (TM_from_str "1RB0LG_1LC1RE_---0LD_1LA1LF_1RF1RA_0LE0RA_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4496_03 : ~halts (TM_from_str "1RB0LG_1LC1RE_---0LD_1LA1LF_1RF1RA_1RB0RA_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1110 d1a=111 *)
Lemma sbc7_4496_04 : ~halts (TM_from_str "1RB0LG_1LC1RE_---0LD_1RA0LA_0RF1RC_1RD0RA_1LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_4496_05 : ~halts (TM_from_str "1RB0LG_1LC1RE_---0LD_1RA1LE_1LF1LA_0LA1LC_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_---0RD_1LA1RE_1RF1RA_0RA1RC_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4496_06 : ~halts (TM_from_str "1RB0LG_1LC1RE_---0LD_1RE1LF_0RF1LG_0LA1LD_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_---0RD_1LE1RF_0LF1RG_0RA1RD_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4496_07 : ~halts (TM_from_str "1RB0LG_1LC1RE_---0LD_1RE1LF_0RF1LG_0LA1RE_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_---0RD_1LE1RF_0LF1RG_0RA1LE_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4496_08 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1LD_0LE1LB_1RF0LA_0RA0RF_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4496_09 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1LD_0LE1LB_1RF0LA_0RG0RF_1LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4496_10 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1LD_0LE1LB_1RF0LA_0RG0RF_1RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_4496_11 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LA0LD_0RA1LF_0LE1RA_1LC0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0RA0RD_0LA1RF_0RE1LA_1RC0RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_4496_12 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LA0LD_0RA1LF_1RB1RA_1LC0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0RA0RD_0LA1RF_1LB1LA_1RC0RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_4496_13 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LA0LD_0RA1LF_1RB1RA_1LC0LC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0RA0RD_0LA1RF_1LB1LA_1RC0RC_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_4496_14 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LA0LD_0RE1LF_1RB1RA_1LC0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0RA0RD_0LE1RF_1LB1LA_1RC0RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.
