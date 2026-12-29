(* SBC7_4395.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4395) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4395_00 : ~halts (TM_from_str "1RB0LG_0RC1RE_0LD0RG_1RE0LE_0RF1RC_1LC1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4395_01 : ~halts (TM_from_str "1RB0LG_0RC1RE_0LD0RG_1RE1RF_0RF---_1LC0LG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4395_02 : ~halts (TM_from_str "1RB0LG_0RC1RE_0LD0RG_1RE1RF_0RF---_1LC1LG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4395_03 : ~halts (TM_from_str "1RB0LG_0RC1RE_0LD0RG_1RE1RF_0RF---_1LC1RB_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4395_04 : ~halts (TM_from_str "1RB0LG_0RC1RE_0RD0RB_1LE1RA_0LF---_0LA0RC_0LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4395_05 : ~halts (TM_from_str "1RB0LG_0RC1RE_0RD0RB_1LE1RA_0LF---_0LA0RC_0LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4395_06 : ~halts (TM_from_str "1RB0LG_0RC1RE_0RD0RB_1LE1RA_0LF---_0LA0RC_0LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4395_07 : ~halts (TM_from_str "1RB0LG_0RC1RE_0RD0RB_1LE1RA_0LF---_0LA0RG_0LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4395_08 : ~halts (TM_from_str "1RB0LG_0RC1RE_0RD0RB_1LE1RA_0LF---_0LA0RG_0LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4395_09 : ~halts (TM_from_str "1RB0LG_0RC1RE_0RD1LG_1LE1RF_0LF---_1RC0LC_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4395_10 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LD0RD_1RB0LA_1LF---_0LA1LF_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LE_1RD0LD_1LB0RA_1RF---_0RA1RF_1RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4395_11 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LD0RD_1RB0LD_1LF---_0LA1LF_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LE_1RD0LD_1LB0RD_1RF---_0RA1RF_1RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0100 d1=0110 d1a=011 *)
Lemma sbc7_4395_12 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LD0RF_1RB1LB_1RC1LF_0LE0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LE_1RD0LF_1LB1RB_1LC1RF_0RE0RA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_4395_13 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LD1LE_1LE---_0LF0LF_1LA0RA_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LE_1RD1RE_1RE---_0RF0RF_1RA0LA_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_4395_14 : ~halts (TM_from_str "1RB0LG_0RC1RE_1RD1RB_1LE0LA_0LF0LF_1LB1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LE_1LD1LB_1RE0RA_0RF0RF_1RB1RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
