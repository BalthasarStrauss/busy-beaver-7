(* SBC7_10526.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10526) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_10526_00 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LE0LD_1LC1LF_0RA---_0RC1LG_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_10526_01 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LE0LD_1LC1LF_0RA---_1LG0RA_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_10526_02 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LE0LD_1LC1LF_0RA---_1RF1LG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_10526_03 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LE0LD_1LC1LF_0RA0LG_1LE1RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_10526_04 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LE0LD_1LC1LF_1RD---_1LG0RA_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_10526_05 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LF0LD_0RE0LG_0LB1RF_0RA---_0RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_10526_06 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LF0LD_0RE1LG_0LB0RA_0RE1RB_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_10526_07 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RA0LD_0RE1LD_0LB1RF_0LC0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_10526_08 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RA0LD_1LC1LE_1LF0LG_---0LA_0RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_10526_09 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RA0LD_1LC1LE_1LF0LG_---0LA_1RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_10526_10 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RA0LD_1LC1LE_1LF1LG_---0LA_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_10526_11 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RA1LD_0RE0LD_1RF0LB_0RG0LC_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10526_12 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RB1LD_0RA1LE_---0LF_0LB0LG_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_1LB1RD_0LA1RE_---0RF_0RB0RG_1RF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10526_13 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RB1LD_1LA1LE_0LB0LF_1LE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_1LB1RD_1RA1RE_0RB0RF_1RE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10526_14 : ~halts (TM_from_str "1RB1RA_1LC0RD_---0LD_1RA1RE_0LF1RC_0RF1LG_1LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
