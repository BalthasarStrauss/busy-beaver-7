(* SBC7_4547.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4547) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_4547_00 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1LE_1LA1LE_0RF0LC_---0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1RE_1RA1RE_0LF0RC_---0LA_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_4547_01 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1LE_1LA1LE_0RF0LC_---0RA_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1RE_1RA1RE_0LF0RC_---0LA_0RC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_4547_02 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1LE_1LA1LE_0RF0LC_---0RA_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1RE_1RA1RE_0LF0RC_---0LA_0RC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_4547_03 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1LE_1LA1LE_0RG0LC_---0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1RE_1RA1RE_0LG0RC_---0LA_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4547_04 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RA_---0LE_1LF1LB_0RE0LG_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4547_05 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RA_---1LE_1RG1LA_0RA0LA_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LA_---1RE_1LG1RA_0LA0RA_0RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4547_06 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RA_0LG0LE_---0LF_0RC1LD_1RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4547_07 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RA_0RG1LE_---1LA_0RG0LA_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LA_0LG1RE_---1RA_0LG0RA_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4547_08 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RA_0RG1LE_---1LA_1RB0LA_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LA_0LG1RE_---1RA_1LB0RA_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4547_09 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RA_0RG1LE_---1LA_1RB0LF_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LA_0LG1RE_---1RA_1LB0RF_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4547_10 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RB_0RB0LE_1LG1LA_0RE---_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LB_0LB0RE_1RG1RA_0LE---_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_4547_11 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RD_1LA1LE_0RF0LC_---0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LD_1RA1RE_0LF0RC_---0LA_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_4547_12 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RD_1LA1LE_0RG0LC_---0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LD_1RA1RE_0LG0RC_---0LA_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4547_13 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RF_0RG1LE_---1LA_1RB0LA_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LF_0LG1RE_---1RA_1LB0RA_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4547_14 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RF_0RG1LE_---1LA_1RB0LF_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LF_0LG1RE_---1RA_1LB0RF_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;1;1;1] [1] [0;1;1] 15000%N. Qed.
