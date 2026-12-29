(* SBC7_2057.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2057) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2057_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1LD_1LG0RE_1RF0LD_0RB0RF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2057_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1LE_1LE0RA_1RF0LG_1RB1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB1RE_1RE0LA_1LF0RG_1LB1LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2057_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1LF_---1LE_1RF1LE_0RA1RG_1LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2057_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1LF_---1LE_1RF1LE_0RA1RG_1LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2057_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1LF_0LE1LD_1RA0RA_---0LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB1RF_0RE1RD_1LA0LA_---0RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101110 d1=110110 d1a=1101 *)
Lemma sbc7_2057_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1LF_0RA1RE_1RB0RD_1LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB1RF_0LA1LE_1LB0LD_1RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_2057_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1LF_0RA1RE_1RB0RG_1LC0LB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB1RF_0LA1LE_1LB0LG_1RC0RB_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101110 d1=110110 d1a=1101 *)
Lemma sbc7_2057_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1LF_0RA1RE_1RE0RD_1LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB1RF_0LA1LE_1LE0LD_1RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2057_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1LF_1LF0RE_1RB1RE_1RE0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB1RF_1RF0LE_1LB1LE_1LE0RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_2057_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1LG_---1RE_1RE0RF_0RA1RE_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB1RG_---1LE_1LE0LF_0LA1LE_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2057_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1LG_0LE1LD_1RA0RF_1RB0LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB1RG_0RE1RD_1LA0LF_1LB0RA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2057_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1LG_0LE1LD_1RF0RA_1RB0LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB1RG_0RE1RD_1LF0LA_1LB0RA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2057_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1LG_0LE1LD_1RF0RF_1RB0LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB1RG_0RE1RD_1LF0LF_1LB0RA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_2057_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1LG_0RA1RE_0RF0RD_---1LA_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB1RG_0LA1LE_0LF0LD_---1RA_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_2057_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1LG_0RA1RE_1RF0RD_---0RD_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB1RG_0LA1LE_1LF0LD_---0LD_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [1;0;1] 15000%N. Qed.
