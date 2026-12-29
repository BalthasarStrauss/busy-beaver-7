(* SBC7_3409.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3409) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3409_00 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_1LA0LF_1LD0RG_0LA0RF_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD---_1RA0RF_1RD0LG_0RA0LF_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3409_01 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_1LA0LF_1LD0RG_0LA1RB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD---_1RA0RF_1RD0LG_0RA1LB_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3409_02 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_1LA0LF_1LD0RG_0LA1RB_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD---_1RA0RF_1RD0LG_0RA1LB_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3409_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_1LA0LF_1LD1LG_0LA1RB_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD---_1RA0RF_1RD1RG_0RA1LB_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3409_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_1LA0LF_1LD1RG_0LA0RF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD---_1RA0RF_1RD1LG_0RA0LF_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3409_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_1LA0RC_1LF1LD_0RE0LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD---_1RA0LC_1RF1RD_0LE0RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_3409_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LA_1LA0RB_1LF---_1RF1LB_0LE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_3409_07 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LD_0LA0RA_1LF0RA_1LA1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0RD_0RA0LA_1RF0LA_1RA1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=011011 d1a=01 *)
Lemma sbc7_3409_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LD_0RE0RF_1LD0LF_1LA1RA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3409_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LF_1LA1RB_1LC---_0LG0RB_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3409_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LF_1LA1RB_1LC---_1LG0RB_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3409_11 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LG_1RE---_1LF1RA_0RD0LC_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_3409_12 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0RA_0LA1RE_1LF1LB_0LA0LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0LA_0RA1LE_1RF1RB_0RA0RD_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_3409_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0RA_0LA1RE_1LF1LB_0LA0LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0LA_0RA1LE_1RF1RB_0RA0RD_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3409_14 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0RA_1LA0LB_1LF0RA_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0LA_1RA0RB_1RF0LA_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
