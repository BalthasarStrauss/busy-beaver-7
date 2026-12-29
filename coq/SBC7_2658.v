(* SBC7_2658.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2658) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2658_00 : ~halts (TM_from_str "1RB0LD_0RC1LC_1RD0LG_0RE1RF_1LF1RA_0LA---_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_2658_01 : ~halts (TM_from_str "1RB0LD_0RC1LC_1RD0RG_0LB1LE_0RB1LF_0LA1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RC_1LD0LG_0RB1RE_0LB1RF_0RA1RE_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;1;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_2658_02 : ~halts (TM_from_str "1RB0LD_0RC1LC_1RD0RG_0LB1LE_1LF0RD_0LA1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RC_1LD0LG_0RB1RE_1RF0LD_0RA1RE_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;1;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_2658_03 : ~halts (TM_from_str "1RB0LD_0RC1LC_1RD0RG_0LB1LE_1LF1LF_0LA1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RC_1LD0LG_0RB1RE_1RF1RF_0RA1RE_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;1;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_2658_04 : ~halts (TM_from_str "1RB0LD_0RC1LC_1RD0RG_0LB1LE_1RD1LF_0LA1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RC_1LD0LG_0RB1RE_1LD1RF_0RA1RE_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;1;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_2658_05 : ~halts (TM_from_str "1RB0LD_0RC1LC_1RD0RG_0LB1LE_1RF1LF_0LA1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RC_1LD0LG_0RB1RE_1LF1RF_0RA1RE_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;1;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_2658_06 : ~halts (TM_from_str "1RB0LD_0RC1LC_1RD1RG_1LE0RA_1LA1LF_1LD0LB_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2658_07 : ~halts (TM_from_str "1RB0LD_0RC1LD_0LD---_1LE0RF_1LA0LD_1RG1RF_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2658_08 : ~halts (TM_from_str "1RB0LD_0RC1LD_0LD1RA_0RE0LB_1LF1RG_0LA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2658_09 : ~halts (TM_from_str "1RB0LD_0RC1LD_0LD1RA_0RE0RG_1LF---_0LA---_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2658_10 : ~halts (TM_from_str "1RB0LD_0RC1LD_0LD1RA_0RE1LD_1LF1RF_0LA0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2658_11 : ~halts (TM_from_str "1RB0LD_0RC1LD_0LD1RA_0RE1LF_1LF0RG_0LA1RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2658_12 : ~halts (TM_from_str "1RB0LD_0RC1LD_0LD1RA_1RE0RF_1LE0LA_1RG0RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2658_13 : ~halts (TM_from_str "1RB0LD_0RC1LD_0LD1RA_1RE0RG_1LF---_0LB0LA_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2658_14 : ~halts (TM_from_str "1RB0LD_0RC1LD_0LD1RA_1RE0RG_1LF---_0RA0LA_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
