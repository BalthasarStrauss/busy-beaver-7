(* SBC7_7403.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7403) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7403_00 : ~halts (TM_from_str "1RB1LC_0LA1LE_1LD1LB_1RC1LB_1RF---_1LA0RG_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_1RD1RB_1LC1RB_1LF---_1RA0LG_1LC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7403_01 : ~halts (TM_from_str "1RB1LC_0LA1LE_1LD1LB_1RC1RA_1RF---_1LA0RG_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_1RD1RB_1LC1LA_1LF---_1RA0LG_1LC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7403_02 : ~halts (TM_from_str "1RB1LC_0LA1LE_1LD1LB_1RD1LB_1RF---_1LA0RG_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_1RD1RB_1LD1RB_1LF---_1RA0LG_1LC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7403_03 : ~halts (TM_from_str "1RB1LC_0LA1LE_1LD1LB_1RD1RA_1RF---_1LA0RG_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_1RD1RB_1LD1LA_1LF---_1RA0LG_1LC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7403_04 : ~halts (TM_from_str "1RB1LC_0LA1LE_1RA0LD_1LA0LB_---1RF_0RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_1LA0RD_1RA0RB_---1LF_0LG0LF_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7403_05 : ~halts (TM_from_str "1RB1LC_0LA1LE_1RA0LD_1LA0LB_1LB1RF_0RE0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_1LA0RD_1RA0RB_1RB1LF_0LE0LG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7403_06 : ~halts (TM_from_str "1RB1LC_0LA1LE_1RA0LD_1LA0LB_1LG1RF_0RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_1LA0RD_1RA0RB_1RG1LF_0LE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7403_07 : ~halts (TM_from_str "1RB1LC_0LA1LE_1RA0LD_1LA0LG_1LB1RF_0RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_1LA0RD_1RA0RG_1RB1LF_0LE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7403_08 : ~halts (TM_from_str "1RB1LC_0LA1LE_1RA0LD_1LA0LG_1LG1RF_0RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_1LA0RD_1RA0RG_1RG1LF_0LE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7403_09 : ~halts (TM_from_str "1RB1LC_0LA1LE_1RD0LF_1RG0RE_1LF0RA_0LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_1LD0RF_1LG0LE_1RF0LA_0RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7403_10 : ~halts (TM_from_str "1RB1LC_0LA1LE_1RD0LG_0RB1LD_1RF0RF_1RC1RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7403_11 : ~halts (TM_from_str "1RB1LC_0LA1LE_1RD0LG_0RB1LD_1RF0RF_1RC1RE_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7403_12 : ~halts (TM_from_str "1RB1LC_0LA1LE_1RD0LG_0RB1LD_1RF0RF_1RC1RE_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_7403_13 : ~halts (TM_from_str "1RB1LC_0LA1LF_0RD---_1LB0RE_1RD1RB_1RE0LG_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RF_0LD---_1RB0LE_1LD1LB_1LE0RG_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_7403_14 : ~halts (TM_from_str "1RB1LC_0LA1LF_0RD---_1LB0RE_1RD1RB_1RF0LG_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RF_0LD---_1RB0LE_1LD1LB_1LF0RG_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
