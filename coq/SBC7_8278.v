(* SBC7_8278.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8278) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_8278_00 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LA1RD_0LA0RE_1RF0LG_0RG---_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8278_01 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LA1RD_0LE0RB_0RB0LG_0RB1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LF_0RA1LD_0RE0LB_0LB0RG_0LB1LC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_8278_02 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LC1RD_0LA0RE_1RF0LB_0RG---_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_8278_03 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LC1RD_0LA0RE_1RF0LB_0RG---_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_8278_04 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LC1RD_0LA0RE_1RF0LG_0RG---_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8278_05 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LD0LC_1LE1LG_1RB0RA_0RE1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LF_0RD0RC_1RE1RG_1LB0LA_0LE1RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8278_06 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LD0LD_1RE0LA_0RB0LC_0RG---_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8278_07 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LD0LD_1RE0LA_0RB0LE_0RG---_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8278_08 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LD0RD_1RF1LE_0LF1LG_0RB0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LF_0RD0LD_1LF1RE_0RF1RG_0LB0RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8278_09 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LD1RD_0LG0RE_1LF1RB_0LA---_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LF_0RD1LD_0RG0LE_1RF1LB_0RA---_1LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_8278_10 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LE0RA_0LC0LC_1LA0LC_0LF0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LF_0RE0LA_0RC0RC_1RA0RC_0RF0LG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8278_11 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LF0RA_0RD0RE_0RB---_1RG0LG_0RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_8278_12 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LF1LD_1LE---_0RB1LA_0LG0RG_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8278_13 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LF1RA_---0RE_0RG0LB_1RG1LC_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8278_14 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LF1RD_1LF0RE_1LF1RB_0LA0RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LF_0RF1LD_1RF0LE_1RF1LB_0RA0LG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
