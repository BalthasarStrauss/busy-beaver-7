(* SBC7_5590.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5590) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5590_00 : ~halts (TM_from_str "1RB0RD_1LB0RC_1RA0LD_1LE1RF_1LC0LG_0LB1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0LC_1LA0RD_1RE1LF_1RC0RG_0RB1LF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5590_01 : ~halts (TM_from_str "1RB0RD_1LB0RC_1RA0LD_1LE1RF_1LC0LG_0LF0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0LC_1LA0RD_1RE1LF_1RC0RG_0RF0LC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_5590_02 : ~halts (TM_from_str "1RB0RD_1LB1LC_0LD0LD_1LE0RF_1LF1LG_1RA0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_0RD0RD_1RE0LF_1RF1RG_1LA0RC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5590_03 : ~halts (TM_from_str "1RB0RD_1LB1LC_0LD0LD_1LE0RG_1LF0RF_1RA0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_0RD0RD_1RE0LG_1RF0LF_1LA0RC_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5590_04 : ~halts (TM_from_str "1RB0RD_1LB1LC_0LD0LD_1LE0RG_1LF1RF_1RA0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_0RD0RD_1RE0LG_1RF1LF_1LA0RC_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5590_05 : ~halts (TM_from_str "1RB0RD_1LB1LC_0LD0LD_1LE1LG_1LF0RF_1RA0LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_0RD0RD_1RE1RG_1RF0LF_1LA0RC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_5590_06 : ~halts (TM_from_str "1RB0RD_1LB1LC_0LD0LD_1LE1RG_1LF0RF_1RA0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_0RD0RD_1RE1LG_1RF0LF_1LA0RC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5590_07 : ~halts (TM_from_str "1RB0RD_1LB1LC_0LD0LE_1LE1RA_1LF0RG_1RA0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_0RD0RE_1RE1LA_1RF0LG_1LA0RA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5590_08 : ~halts (TM_from_str "1RB0RD_1LB1LC_0RA0RF_1RG1RE_1RA0LF_1LE1LF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5590_09 : ~halts (TM_from_str "1RB0RD_1LB1LC_1LD0RA_1RE0LF_0LC1RE_1LE0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1RD0LA_1LE0RF_0RC1LE_1RE0RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5590_10 : ~halts (TM_from_str "1RB0RD_1LB1LC_1LD0RA_1RE0LF_0LC1RE_1LE0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1RD0LA_1LE0RF_0RC1LE_1RE0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5590_11 : ~halts (TM_from_str "1RB0RD_1LB1LC_1LD1LF_0LE1RA_1RA---_0LG0RD_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1RD1RF_0RE1LA_1LA---_0RG0LD_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110100 d1=110110 d1a=11 *)
Lemma sbc7_5590_12 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LE_1LE0RC_0LF0RC_0LA1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RE_1RE0LC_0RF0LC_0RA1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_5590_13 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LE_1LE0RC_0LF1LG_0LA1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RE_1RE0LC_0RF1RG_0RA1LF_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110100 d1=110110 d1a=11 *)
Lemma sbc7_5590_14 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LE_1LE0RC_1LF0RC_0RF0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RE_1RE0LC_1RF0LC_0LF0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;0;0] 15000%N. Qed.
