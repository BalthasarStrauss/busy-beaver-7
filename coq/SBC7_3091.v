(* SBC7_3091.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3091) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3091_00 : ~halts (TM_from_str "1RB0LE_0LC0LC_1LA0RD_1RC1LB_1LF---_1RG0LG_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RC_1RA0LD_1LC1RB_1RF---_1LG0RG_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3091_01 : ~halts (TM_from_str "1RB0LE_0LC0LC_1LE0RD_1RE---_0RF1LG_1LC1RA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RC_1RE0LD_1LE---_0LF1RG_1RC1LA_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_3091_02 : ~halts (TM_from_str "1RB0LE_0LC0LC_1RE1LD_0RA0LD_0RF0RG_1LB1RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_3091_03 : ~halts (TM_from_str "1RB0LE_0LC0LC_1RG1LD_0RA0LD_0RF---_1LB1RC_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3091_04 : ~halts (TM_from_str "1RB0LE_0LC0LD_---0RD_1LE0LA_1LF1LB_1RG0RF_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RD_---0LD_1RE0RA_1RF1RB_1LG0LF_1RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_3091_05 : ~halts (TM_from_str "1RB0LE_0LC0LD_1RF1LD_0RA0LC_1LB0RC_1RG---_1RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_3091_06 : ~halts (TM_from_str "1RB0LE_0LC0LE_---0RD_1LE1RA_1LF0RF_1RC1LG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RE_---0LD_1RE1LA_1RF0LF_1LC1RG_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_3091_07 : ~halts (TM_from_str "1RB0LE_0LC0LE_---0RD_1LE1RA_1LF0RF_1RC1LG_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RE_---0LD_1RE1LA_1RF0LF_1LC1RG_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_3091_08 : ~halts (TM_from_str "1RB0LE_0LC0LE_---0RD_1LE1RA_1LF0RF_1RC1LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RE_---0LD_1RE1LA_1RF0LF_1LC1RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3091_09 : ~halts (TM_from_str "1RB0LE_0LC0LE_0LA0RD_1LE1LD_0LF0RG_1RA1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RE_0RA0LD_1RE1RD_0RF0LG_1LA1RC_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3091_10 : ~halts (TM_from_str "1RB0LE_0LC0LE_0LF0RD_1LE---_0LF0RF_1RA1LG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RE_0RF0LD_1RE---_0RF0LF_1LA1RG_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3091_11 : ~halts (TM_from_str "1RB0LE_0LC0LE_0RE0RD_1LE---_0LF0RF_1RA1LG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RE_0LE0LD_1RE---_0RF0LF_1LA1RG_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3091_12 : ~halts (TM_from_str "1RB0LE_0LC0LE_0RG0LD_1LA---_0LF1RD_1LC0RC_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RE_0LG0RD_1RA---_0RF1LD_1RC0LC_1LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3091_13 : ~halts (TM_from_str "1RB0LE_0LC0LE_0RG0RD_1LE---_0LF0RF_1RC1LG_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RE_0LG0LD_1RE---_0RF0LF_1LC1RG_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3091_14 : ~halts (TM_from_str "1RB0LE_0LC0LE_1LB0RD_1RC1LB_1LF---_1RC0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RE_1RB0LD_1LC1RB_1RF---_1LC0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
