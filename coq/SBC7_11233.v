(* SBC7_11233.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11233) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11233_00 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RF1LD_1LE1RE_0LC0LB_0RA---_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LG_1LF1RD_1RE1LE_0RC0RB_0LA---_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=10 qR=00 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_11233_01 : ~halts (TM_from_str "1RB1RD_0LC1LA_1RA0LD_1LB0RE_1RF0LA_0RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1;0] [0;0] [0;1] [0;0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11233_02 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LE_0LB---_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11233_03 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LF_1LB---_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11233_04 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RC1RD_1RE0RF_0LB0LB_1RA0RG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11233_05 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RC1RD_1RE0RG_1RF0LB_0LE---_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11233_06 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RC1RD_1RE0RG_1RF0LB_1LE---_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_11233_07 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RE1LD_0LB0RG_0RF---_0RG1RA_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1RB_1LE1RD_0RB0LG_0LF---_0LG1LA_0RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_11233_08 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RF0LD_1LE0RC_1LC0LB_0RA0RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1RB_1LF0RD_1RE0LC_1RC0RB_0LA0LG_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_11233_09 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RF0LD_1LE0RG_1LC0LB_0RA0RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1RB_1LF0RD_1RE0LG_1RC0RB_0LA0LD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_11233_10 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RF1LD_1LE0RG_0LC0LB_0RA---_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1RB_1LF1RD_1RE0LG_0RC0RB_0LA---_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_11233_11 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RF1LD_1LE0RG_1LC0LB_0RA0RD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1RB_1LF1RD_1RE0LG_1RC0RB_0LA0LD_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11233_12 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RF1LD_1RE0RG_0LC0LB_0RA---_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1RB_1LF1RD_1LE0LG_0RC0RB_0LA---_1RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11233_13 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RF1RD_0RE0RG_1LB0LE_1RC---_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11233_14 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RF1RD_1RE0RF_0LB0LB_1RA0RG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
