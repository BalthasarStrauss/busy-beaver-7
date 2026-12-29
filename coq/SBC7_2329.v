(* SBC7_2329.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2329) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_2329_00 : ~halts (TM_from_str "1RB0LC_1RC0LC_1LD0RA_---0LE_0LA0LF_1LE0LG_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RC_1RD0LA_---0RE_0RA0RF_1RE0RG_1LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_2329_01 : ~halts (TM_from_str "1RB0LC_1RC0LC_1LD0RA_0LF0LE_0LG0LF_1LE1LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RC_1RD0LA_0RF0RE_0RG0RF_1RE1RC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_2329_02 : ~halts (TM_from_str "1RB0LC_1RC0LC_1LD0RA_0RE0LE_1RD0LF_1LG---_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RC_1RD0LA_0LE0RE_1LD0RF_1RG---_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_2329_03 : ~halts (TM_from_str "1RB0LC_1RC0LC_1LD0RA_0RE1LC_0LA0LF_1LE1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RC_1RD0LA_0LE1RC_0RA0RF_1RE1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_2329_04 : ~halts (TM_from_str "1RB0LC_1RC0LC_1LD0RA_0RE1LC_0LA0LF_1LE1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RC_1RD0LA_0LE1RC_0RA0RF_1RE1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_2329_05 : ~halts (TM_from_str "1RB0LC_1RC0LC_1LD0RA_0RF0LE_---1LD_0LA0LG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RC_1RD0LA_0LF0RE_---1RD_0RA0RG_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_2329_06 : ~halts (TM_from_str "1RB0LC_1RC0LC_1LD0RA_0RF1LE_---0RB_0LA0LG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RC_1RD0LA_0LF1RE_---0LB_0RA0RG_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_2329_07 : ~halts (TM_from_str "1RB0LC_1RC0LC_1LD0RA_0RG0LE_1LB0LF_1LD---_0RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_2329_08 : ~halts (TM_from_str "1RB0LC_1RC0LC_1LD0RA_0RG1LE_---1RF_1LG1LC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RC_1RD0LA_0LG1RE_---1LF_1RG1RC_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_2329_09 : ~halts (TM_from_str "1RB0LC_1RC0LC_1LD0RF_1LE0LA_1RE1RF_0RG0RA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_2329_10 : ~halts (TM_from_str "1RB0LC_1RC0LC_1LD0RF_1LE0LA_1RE1RF_1RG0RA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_2329_11 : ~halts (TM_from_str "1RB0LC_1RC0LC_1LD0RF_1LE0LB_1RE1RF_0RG0RA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_2329_12 : ~halts (TM_from_str "1RB0LC_1RC0LC_1LD0RF_1LE0LB_1RE1RF_1RG0RA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_2329_13 : ~halts (TM_from_str "1RB0LC_1RC0LC_1LD0RF_1LG0LE_---1LF_0RA0RA_1RG1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2329_14 : ~halts (TM_from_str "1RB0LC_1RC0LC_1LD0RG_1LF0LE_---0LC_1RF1RG_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.
