(* SBC7_7751.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7751) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7751_00 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_0RE1RF_1RG0LB_0RE0RB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7751_01 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_0RE1RG_1RF0LF_0RC---_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7751_02 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_0RE1RG_1RF0LF_0RC---_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7751_03 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_0RE1RG_1RF0LF_0RG---_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7751_04 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_0RE1RG_1RF0LF_1LA---_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7751_05 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_1RE1RF_---0LC_0RG0RB_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7751_06 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_1RE1RF_---0LC_0RG0RB_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_7751_07 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LG_1RE---_1RG1RF_0RE0LA_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7751_08 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LD---_1LE0RA_1LF1RE_1RE1LG_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_0RD---_1RE0LA_1RF1LE_1LE1RG_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7751_09 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LD1LF_0RE1LC_1RB0LD_0LE0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_0RD1RF_0LE1RC_1LB0RD_0RE0RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_7751_10 : ~halts (TM_from_str "1RB1LC_1LA1RD_0RB0RA_0RF0RE_1LF---_0LG1RA_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_7751_11 : ~halts (TM_from_str "1RB1LC_1LA1RD_0RB0RB_0RF0RE_1LF---_0LG1RA_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=- *)
Lemma sbc7_7751_12 : ~halts (TM_from_str "1RB1LC_1LA1RD_0RB1LA_1RE0RB_1RF0LG_0LE---_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=- *)
Lemma sbc7_7751_13 : ~halts (TM_from_str "1RB1LC_1LA1RD_0RB1LA_1RE0RB_1RF0LG_1LE---_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7751_14 : ~halts (TM_from_str "1RB1LC_1LA1RD_0RD1LC_1RE0LB_0RA0RF_0LC0RG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
