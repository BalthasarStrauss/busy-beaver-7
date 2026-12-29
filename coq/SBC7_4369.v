(* SBC7_4369.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4369) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4369_00 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RF_1LD0LA_1RB1RB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4369_01 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0RE1RA_1LF0LA_0LE---_1LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_4369_02 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RG_1LA1RD_0RF---_1RG0LG_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A G C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4369_03 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD1LD_1LE1RA_0LF0RB_0LA---_0LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4369_04 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD1LD_1LE1RA_0LF0RB_0LA---_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4369_05 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD1LD_1LE1RA_0LF0RB_0LA---_0RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4369_06 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD1LD_1LE1RA_0LF0RB_0LA---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4369_07 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD---_0RB1RA_1RF1RG_1LG0RD_1LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4369_08 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD0RD_1RE0LG_1RC1LF_---0RB_1LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=111001 d1a=1 *)
Lemma sbc7_4369_09 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD0RG_1LD0RB_0LA0LF_1LE---_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD0LG_1RD0LB_0RA0RF_1RE---_1RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_4369_10 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD0RG_1LE0RB_0LA0LF_1LE---_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD0LG_1RE0LB_0RA0RF_1RE---_1RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_4369_11 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD0RG_1LE0RB_0LA0LF_1LE---_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD0LG_1RE0LB_0RA0RF_1RE---_1RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=011001 d1a=011 *)
Lemma sbc7_4369_12 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD1RA_1LE---_0RB1RF_0LC1LG_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD1LA_1RE---_0LB1LF_0RC1RG_1RF0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;1] [0;1;1;0;0;1] [1;0;1;1;0;1] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4369_13 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD1RD_0LE0LG_1RC1RF_0RB---_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4369_14 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD1RG_0LE1RA_0LG0RF_0RB---_1RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.
