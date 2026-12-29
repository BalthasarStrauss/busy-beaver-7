(* SBC7_1938.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1938) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_1938_00 : ~halts (TM_from_str "1RB0LC_0RC1LD_1RD1RG_0LE0LA_1RD1LF_1LB1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RD_1LD1LG_0RE0RA_1LD1RF_1RB1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_1938_01 : ~halts (TM_from_str "1RB0LC_0RC1LE_0LD1RF_1LB1RA_0LF1LG_0RA0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_0RD1LF_1RB1LA_0RF1RG_0LA0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1938_02 : ~halts (TM_from_str "1RB0LC_0RC1LE_0LD1RG_1LA0LB_1RG1LF_1RG---_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_0RD1LG_1RA0RB_1LG1RF_1LG---_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1938_03 : ~halts (TM_from_str "1RB0LC_0RC1LE_0LD1RG_1RE1LF_0RF---_1LC0RC_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_0RD1LG_1LE1RF_0LF---_1RC0LC_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1938_04 : ~halts (TM_from_str "1RB0LC_0RC1LE_0RD0LA_1LA1RF_0RG1LF_1RA0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1938_05 : ~halts (TM_from_str "1RB0LC_0RC1LE_0RD0LA_1LA1RF_1LF0RB_1RA0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1938_06 : ~halts (TM_from_str "1RB0LC_0RC1LE_0RD0LA_1LA1RF_1RE1LF_1RA0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1938_07 : ~halts (TM_from_str "1RB0LC_0RC1LE_0RD0LA_1LA1RG_0RF1LF_1RA0RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1938_08 : ~halts (TM_from_str "1RB0LC_0RC1LE_0RD0LA_1LE1RF_1LF0RB_1RA0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_1938_09 : ~halts (TM_from_str "1RB0LC_0RC1LE_0RD0LA_1LE1RF_1LF1LG_1RA---_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1938_10 : ~halts (TM_from_str "1RB0LC_0RC1LE_0RD0LC_1LE1RG_0LF0RF_0LA0RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_1938_11 : ~halts (TM_from_str "1RB0LC_0RC1LE_0RD0RA_0LE1LB_1LF0LA_0LG---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_0LD0LA_0RE1RB_1RF0RA_0RG---_1LD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;1;0] [0;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1938_12 : ~halts (TM_from_str "1RB0LC_0RC1LE_0RD0RG_1RE1RC_0LF0RB_0LA1LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1938_13 : ~halts (TM_from_str "1RB0LC_0RC1LE_0RD0RG_1RE1RC_0LF0RB_0LA1LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1938_14 : ~halts (TM_from_str "1RB0LC_0RC1LE_0RD0RG_1RE1RC_0LF0RB_0LA1LE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.
