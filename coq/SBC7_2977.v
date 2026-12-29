(* SBC7_2977.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2977) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2977_00 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LF1LE_1RC---_0RD0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RF1RE_1LC---_0LD0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2977_01 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LF1LE_1RC---_1LA0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RF1RE_1LC---_1RA0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2977_02 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LF1LE_1RC---_1LA0LG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RF1RE_1LC---_1RA0RG_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2977_03 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LF1LE_1RC---_1LB0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RF1RE_1LC---_1RB0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2977_04 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LF1LE_1RC---_1LE0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RF1RE_1LC---_1RE0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2977_05 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LF1LE_1RC---_1LG0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RF1RE_1LC---_1RG0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2977_06 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LF1LE_1RC---_1RB0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RF1RE_1LC---_1LB0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2977_07 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LF1LE_1RC---_1RC0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RF1RE_1LC---_1LC0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2977_08 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LG1LE_1LF0LF_0LA1RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RG1RE_1RF0RF_0RA1LC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2977_09 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LG1LE_1LF0LF_0LA1RC_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RG1RE_1RF0RF_0RA1LC_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2977_10 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LG1LE_1LF0RB_0LA1RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RG1RE_1RF0LB_0RA1LC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2977_11 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LG1LE_1LF0RD_0LA1RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RG1RE_1RF0LD_0RA1LC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2977_12 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LG1LE_1LF1LA_0LA1RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RG1RE_1RF1RA_0RA1LC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2977_13 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LG1LE_1LF1LF_0LA1RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RG1RE_1RF1RF_0RA1LC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2977_14 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LG1LE_1LF1RC_0LA1RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RG1RE_1RF1LC_0RA1LC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
