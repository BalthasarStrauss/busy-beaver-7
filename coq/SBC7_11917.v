(* SBC7_11917.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11917) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11917_00 : ~halts (TM_from_str "1RB1RF_0LC1LG_1RC1LD_1LE0RA_0RE1LB_0RA1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RG_1LC1RD_1RE0LA_0LE1RB_0LA1LB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11917_01 : ~halts (TM_from_str "1RB1RF_0LC1LG_1RE1LD_0LC0RE_0RA0LA_0RD0RB_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11917_02 : ~halts (TM_from_str "1RB1RF_0LC1LG_1RE1LD_0LC0RE_0RA0LA_0RD0RB_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11917_03 : ~halts (TM_from_str "1RB1RF_0LC1LG_1RE1LD_0LC0RE_0RA0LA_0RD1RB_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11917_04 : ~halts (TM_from_str "1RB1RF_0LC1LG_1RE1LD_0LE0RA_0RF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RG_1LE1RD_0RE0LA_0LF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11917_05 : ~halts (TM_from_str "1RB1RF_0LC1LG_1RE1LD_1LB0RA_1RC---_0RA1RB_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RG_1LE1RD_1RB0LA_1LC---_0LA1LB_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11917_06 : ~halts (TM_from_str "1RB1RF_0LC1LG_1RF1LD_1LE0LB_0RD1LB_0RA0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RG_1LF1RD_1RE0RB_0LD1RB_0LA0RE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11917_07 : ~halts (TM_from_str "1RB1RF_0LC1LG_1RF1LD_1LE0RA_0LC1LB_0RA1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RG_1LF1RD_1RE0LA_0RC1RB_0LA1LB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11917_08 : ~halts (TM_from_str "1RB1RF_0LC1LG_1RF1LD_1LE0RA_0RE1LB_0RA1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RG_1LF1RD_1RE0LA_0LE1RB_0LA1LB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11917_09 : ~halts (TM_from_str "1RB1RF_0LC1LG_1RG1LD_0LE0RA_0RF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RG_1LG1RD_0RE0LA_0LF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11917_10 : ~halts (TM_from_str "1RB1RF_0LC1RA_0RE1LD_1LE0LG_1RA1LE_0RB0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111111 d1a=1111 *)
Lemma sbc7_11917_11 : ~halts (TM_from_str "1RB1RF_0LC1RA_1LA1LD_0LE0LF_1LB---_0RG0RE_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111111 d1a=1111 *)
Lemma sbc7_11917_12 : ~halts (TM_from_str "1RB1RF_0LC1RA_1LA1LD_0LE0LF_1LB0RB_0RE0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111111 d1a=1111 *)
Lemma sbc7_11917_13 : ~halts (TM_from_str "1RB1RF_0LC1RA_1LA1LD_0LE0LF_1LB0RB_0RE0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=111111 d1a=1 *)
Lemma sbc7_11917_14 : ~halts (TM_from_str "1RB1RF_0LC1RA_1LA1LD_0LE0LF_1LF---_0RG0LA_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1] [1;1;1] 15000%N. Qed.
