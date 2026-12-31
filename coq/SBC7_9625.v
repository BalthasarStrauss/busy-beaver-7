(* SBC7_9625.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9625) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9625_00 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_9625_01 : ~halts (TM_from_str "1RB1LE_1RC1LA_0RD---_0RE0LE_1LF0RG_0LG0RD_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RA_0LD---_0LE0RE_1RF0LG_0RG0LD_0RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9625_02 : ~halts (TM_from_str "1RB1LE_1RC1LA_0RD---_1LE0RF_0LB0LE_0LB0RG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RA_0LD---_1RE0LF_0RB0RE_0RB0LG_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9625_03 : ~halts (TM_from_str "1RB1LE_1RC1LA_0RD---_1LE0RF_0LB0LE_0LB0RG_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RA_0LD---_1RE0LF_0RB0RE_0RB0LG_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9625_04 : ~halts (TM_from_str "1RB1LE_1RC1LA_0RD---_1LE0RF_0LB0LE_0LB0RG_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RA_0LD---_1RE0LF_0RB0RE_0RB0LG_0LA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9625_05 : ~halts (TM_from_str "1RB1LE_1RC1LA_0RD---_1LE0RF_0LB0LE_0LB0RG_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RA_0LD---_1RE0LF_0RB0RE_0RB0LG_0LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_9625_06 : ~halts (TM_from_str "1RB1LE_1RC1LA_0RD0LF_0RE0LE_1LF1RC_0LG0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RA_0LD0RF_0LE0RE_1RF1LC_0RG0LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9625_07 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LC0RD_0RE1LC_1LF1RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RB_0RC0LD_0LE1RC_1RF1LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9625_08 : ~halts (TM_from_str "1RB1LE_1RC1LB_0RD1RG_1RE0LF_0LD0RD_1LA---_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9625_09 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LB1RD_1RE0RC_0RF0LG_1LG---_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_9625_10 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RG_1LA1RD_1LF0LF_1LC1LE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RB_1RD0LG_1RA1LD_1RF0RF_1RC1RE_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9625_11 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD1RG_0RC0LE_---0LF_1RA0LA_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9625_12 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD1RG_1LC0LE_---0LF_1RA0LA_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_9625_13 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD1RD_1LE0RA_0RC0LF_1RA0LG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9625_14 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD1RF_0LA---_1RB1LF_0RG0RC_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
