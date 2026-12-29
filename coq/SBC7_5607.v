(* SBC7_5607.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5607) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5607_00 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE1RG_1RC1RF_0RD1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5607_01 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RG0RD_0RG0RE_0LF---_1LA1LB_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5607_02 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RG1LD_1LE0RB_0RD0LC_1LB---_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5607_03 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RG1LD_1LE0RB_0RD1RA_1LB---_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5607_04 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RG1RD_0RG0RE_0LF---_1LA1LB_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5607_05 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RG1RD_0RG1RE_0LB---_0LA1LB_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5607_06 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RG1RD_0RG1RE_0LB---_1LA1LB_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=010101 d1a=01 *)
Lemma sbc7_5607_07 : ~halts (TM_from_str "1RB0RD_1LC0LG_---0LD_1LE0LB_1RF0LF_1RA0RE_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=010101 d1a=01 *)
Lemma sbc7_5607_08 : ~halts (TM_from_str "1RB0RD_1LC0LG_---0LD_1LE0LB_1RF0LF_1RA0RE_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5607_09 : ~halts (TM_from_str "1RB0RD_1LC0LG_---1RA_1LE1RB_0LF0RB_1RB1LD_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RG_---1LA_1RE1LB_0RF0LB_1LB1RD_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5607_10 : ~halts (TM_from_str "1RB0RD_1LC0LG_---1RA_1LE1RB_0LF0RB_1RB1LD_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RG_---1LA_1RE1LB_0RF0LB_1LB1RD_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_5607_11 : ~halts (TM_from_str "1RB0RD_1LC0LG_0LE0LD_0LE1LF_1RF1LB_0RA---_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RG_0RE0RD_0RE1RF_1LF1RB_0LA---_0LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_5607_12 : ~halts (TM_from_str "1RB0RD_1LC0LG_0LE0LD_0LE1LF_1RF1LB_0RA---_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RG_0RE0RD_0RE1RF_1LF1RB_0LA---_0LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_5607_13 : ~halts (TM_from_str "1RB0RD_1LC0LG_0LE0LD_0LE1LF_1RF1LB_0RA---_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RG_0RE0RD_0RE1RF_1LF1RB_0LA---_0LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_5607_14 : ~halts (TM_from_str "1RB0RD_1LC0LG_0LE0LD_0LE1LF_1RF1LB_0RA---_0RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RG_0RE0RD_0RE1RF_1LF1RB_0LA---_0LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
