(* SBC7_2853.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2853) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_2853_00 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD1RG_1LE0LF_0RD0RB_1LA0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2853_01 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0LG_0LB0LE_1LF---_0LA0LC_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0RG_0RB0RE_1RF---_0RA0RC_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2853_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0LG_0LB0LE_1LF---_1LC0LC_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0RG_0RB0RE_1RF---_1RC0RC_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2853_03 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0LG_1LE1LD_0LF0LF_0LC0RE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0RG_1RE1RD_0RF0RF_0RC0LE_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_2853_04 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RA_---0LE_1LF0LG_0LC0LE_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LA_---0RE_1RF0RG_0RC0RE_0RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2853_05 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RA_0LB0LE_1LF---_0LA0LG_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LA_0RB0RE_1RF---_0RA0RG_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2853_06 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RA_0LB0LE_1LF0LG_0LC0LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LA_0RB0RE_1RF0RG_0RC0RE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2853_07 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RA_0LC0LE_1LD0LF_0LG---_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LA_0RC0RE_1RD0RF_0RG---_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2853_08 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RA_0LC0LE_1LF---_0LA0LG_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LA_0RC0RE_1RF---_0RA0RG_0LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2853_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RA_0LC0LE_1LF---_0LA0LG_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LA_0RC0RE_1RF---_0RA0RG_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2853_10 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RA_0LC0LE_1LF0LG_0LC0LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LA_0RC0RE_1RF0RG_0RC0RE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_2853_11 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RA_0LE1RD_0LC0LF_1LE0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LA_0RE1LD_0RC0RF_1RE0RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_2853_12 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RA_0LE1RD_0LC0LF_1LE0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LA_0RE1LD_0RC0RF_1RE0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2853_13 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RA_0LF0LE_1LD0LG_1LA0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LA_0RF0RE_1RD0RG_1RA0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2853_14 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RA_0LF0LE_1LD0LG_1LB0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LA_0RF0RE_1RD0RG_1RB0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
