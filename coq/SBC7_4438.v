(* SBC7_4438.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4438) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4438_00 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE0LD_1LC1RF_1LA0LF_0RE1LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RE0RD_1RC1LF_1RA0RF_0LE1RE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat D C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4438_01 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE0LD_1LC1RF_1LA0LF_1RB1LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RE0RD_1RC1LF_1RA0RF_1LB1RE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat D C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4438_02 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE0RB_1RC1RF_1LA0LB_0LE0RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4438_03 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE0RB_1RC1RF_1LA0LB_1LE0RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4438_04 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE1RB_1RC0RG_0LF0LE_1RG1LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_4438_05 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE1RD_0LG0RC_1LF---_1LA0LE_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RE1LD_0RG0LC_1RF---_1RA0RE_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_4438_06 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LF1LD_1RC0RE_1RA1RB_0LA1LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RF1RD_1LC0LE_1LA1LB_0RA1RC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4438_07 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LF1RD_1LE0RD_0RC0LF_1LA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RF1LD_1RE0LD_0LC0RF_1RA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4438_08 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LF1RD_1LE0RD_0RC0LF_1LA---_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RF1LD_1RE0LD_0LC0RF_1RA---_0RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4438_09 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RB0LD_1LE1LF_0RF0LB_0LA1RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1LB0RD_1RE1RF_0LF0RB_0RA1LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4438_10 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RC1RB_1RE---_1LF0RF_0RB0LG_1LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4438_11 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RC1RB_1RE---_1LF0RF_0RB0LG_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4438_12 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RD1LA_0RB0RE_1RF0LD_0RG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4438_13 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RD1LA_0RB0RE_1RF0LD_1RB0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4438_14 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RD1LA_0RB0RE_1RF1LC_0RG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
