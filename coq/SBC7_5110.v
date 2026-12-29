(* SBC7_5110.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5110) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5110_00 : ~halts (TM_from_str "1RB0RC_0LA0RE_0LD1RG_1RE0LE_0RF1LC_1LC1RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5110_01 : ~halts (TM_from_str "1RB0RC_0LA0RE_0LD1RG_1RE1LC_0RF---_1LC1RG_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5110_02 : ~halts (TM_from_str "1RB0RC_0LA0RE_1LD0RB_1LE---_1RF0LG_1RA0RF_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5110_03 : ~halts (TM_from_str "1RB0RC_0LA0RE_1LD0RC_1LE---_1RF0LG_1RA0RF_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5110_04 : ~halts (TM_from_str "1RB0RC_0LA0RE_1LD0RG_1LE---_1RF0LG_1RA0RF_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_5110_05 : ~halts (TM_from_str "1RB0RC_0LA0RE_1LD1RA_1LE0RF_1LF0LG_1RA0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LE_1RD1LA_1RE0LF_1RF0RG_1LA0RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5110_06 : ~halts (TM_from_str "1RB0RC_0LA0RE_1LD1RA_1LE0RF_1LF1LG_1RA0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LE_1RD1LA_1RE0LF_1RF1RG_1LA0RD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5110_07 : ~halts (TM_from_str "1RB0RC_0LA0RE_1LD1RA_1LE0RG_0RE1LF_1LG---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LE_1RD1LA_1RE0LG_0LE1RF_1RG---_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5110_08 : ~halts (TM_from_str "1RB0RC_0LA0RE_1LD1RB_1LE---_1RF0LG_1RA0RF_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5110_09 : ~halts (TM_from_str "1RB0RC_0LA0RE_1LD1RG_1LE---_1RF0LG_1RA0RF_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5110_10 : ~halts (TM_from_str "1RB0RC_0LA0RE_1RD---_1RE0LE_0RF0LG_1LG1RA_0LD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5110_11 : ~halts (TM_from_str "1RB0RC_0LA0RE_1RD---_1RE0LE_0RF0LG_1LG1RA_0LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_5110_12 : ~halts (TM_from_str "1RB0RC_0LA0RE_1RD0LE_0RE0RB_1LF1RB_1LG---_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LE_1LD0RE_0LE0LB_1RF1LB_1RG---_1RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_5110_13 : ~halts (TM_from_str "1RB0RC_0LA0RE_1RD0LE_1LE0RB_1LF1RB_1LG---_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LE_1LD0RE_1RE0LB_1RF1LB_1RG---_1RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_5110_14 : ~halts (TM_from_str "1RB0RC_0LA0RE_1RD0RG_1LE0RA_1LF0LD_0LA1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LE_1LD0LG_1RE0LA_1RF0RD_0RA1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
