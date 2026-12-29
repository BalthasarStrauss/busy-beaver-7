(* SBC7_6649.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6649) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6649_00 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD1LF_0LE0RB_1RF0LC_0RA---_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1RD1RF_0RE0LB_1LF0RC_0LA---_1LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6649_01 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD1LF_0LE0RB_1RF0LC_0RA---_1RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1RD1RF_0RE0LB_1LF0RC_0LA---_1LF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6649_02 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD1LF_0LE1LD_1RF0LC_0RA---_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1RD1RF_0RE1RD_1LF0RC_0LA---_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6649_03 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD1LF_0LE1LD_1RF0LC_0RA---_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1RD1RF_0RE1RD_1LF0RC_0LA---_1LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6649_04 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD1LF_0LE1LD_1RF0LC_0RA---_1RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1RD1RF_0RE1RD_1LF0RC_0LA---_1LF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6649_05 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD1RE_0LE0RA_1RF0LF_0RC1LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_6649_06 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LD_1LF0RE_1RA0LC_1LE1RE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RD_1RF0LE_1LA0RC_1RE1LE_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6649_07 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_---0RE_---1RA_0LA0RC_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_---0LE_---1LA_0RA0LC_1RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6649_08 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_---0RE_0LA1RA_0LA0RC_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_---0LE_0RA1LA_0RA0LC_1RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6649_09 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_---0RE_0RB1RA_0LA0RE_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_---0LE_0LB1LA_0RA0LE_1RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6649_10 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_---0RE_0RC1RA_0LA0RC_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_---0LE_0LC1LA_0RA0LC_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6649_11 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_---0RE_1LA1RA_0LA1RE_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_---0LE_1RA1LA_0RA1LE_1RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6649_12 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_---0RE_1RA1RA_1LC1RF_0RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6649_13 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_---0RE_1RD1RA_0LA0RE_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_---0LE_1LD1LA_0RA0LE_1RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6649_14 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_---0RE_1RD1RA_0LA0RE_1LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_---0LE_1LD1LA_0RA0LE_1RF1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.
