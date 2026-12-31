(* SBC7_8265.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8265) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8265_00 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RA0RA_0RE1RC_0RB0LF_1LA0RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8265_01 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RA0RD_0RF1RE_1LA0RF_0RB0LE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8265_02 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RE0RD_1LE0RB_0LG0LF_1LA---_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_0LE0LD_1RE0LB_0RG0RF_1RA---_1RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8265_03 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1RA_0LB0LE_1LF---_1LD1LF_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1RA1LA_0RB0RE_1RF---_1RD1RF_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8265_04 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1RC_0LE0LA_0LF---_1LA0RE_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1RA1LC_0RE0RA_0RF---_1RA0LE_0LG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8265_05 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1RC_0LE0LA_0LF---_1LA1LA_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1RA1LC_0RE0RA_0RF---_1RA1RA_0LG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8265_06 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1RC_0LE0LA_0LF---_1RE1LA_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1RA1LC_0RE0RA_0RF---_1LE1RA_0LG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_8265_07 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1RC_0LE0LA_0LF0LG_0LC0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1RA1LC_0RE0RA_0RF0RG_0RC0RE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8265_08 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1RC_0LE0LA_0RF0LF_0RF0LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1RA1LC_0RE0RA_0LF0RF_0LF0RB_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8265_09 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1RC_1LE0LA_0LF---_1LA0RE_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1RA1LC_1RE0RA_0RF---_1RA0LE_0LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8265_10 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1RC_1LE0LA_0LF---_1LA1LA_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1RA1LC_1RE0RA_0RF---_1RA1RA_0LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8265_11 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1RC_1LE0LA_0LF---_1RE1LA_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1RA1LC_1RE0RA_0RF---_1LE1RA_0LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8265_12 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1RC_1LE0LA_0LF1RB_0RB0RE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1RA1LC_1RE0RA_0RF1LB_0LB0LE_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8265_13 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1RC_1LE0LA_0LF1RB_1LA0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1RA1LC_1RE0RA_0RF1LB_1RA0LE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8265_14 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1RC_1RE0LA_1LA0LF_0RC1LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1RA1LC_1LE0RA_1RA0RF_0LC1RE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
