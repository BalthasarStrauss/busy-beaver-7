(* SBC7_1083.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1083) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1083_00 : ~halts (TM_from_str "1RB0LA_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_1LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1083_01 : ~halts (TM_from_str "1RB0LA_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_1LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1083_02 : ~halts (TM_from_str "1RB0LA_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_1LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1083_03 : ~halts (TM_from_str "1RB0LA_0LC---_1LE0RD_1RC0RA_1LF1LC_1LG0LB_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1RE0LD_1LC0LA_1RF1RC_1RG0RB_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1083_04 : ~halts (TM_from_str "1RB0LA_0LC---_1LE0RD_1RC0RA_1LF1LC_1LG0LB_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1RE0LD_1LC0LA_1RF1RC_1RG0RB_1LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1083_05 : ~halts (TM_from_str "1RB0LA_0LC---_1LE0RD_1RC0RA_1LF1LC_1LG0LB_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1RE0LD_1LC0LA_1RF1RC_1RG0RB_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1083_06 : ~halts (TM_from_str "1RB0LA_0LC---_1LE0RD_1RC0RA_1LF1LC_1RC0LG_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1RE0LD_1LC0LA_1RF1RC_1LC0RG_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1083_07 : ~halts (TM_from_str "1RB0LA_0LC---_1LE1RD_0RC0LE_0LF0RA_1RC1LG_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1RE1LD_0LC0RE_0RF0LA_1LC1RG_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_1083_08 : ~halts (TM_from_str "1RB0LA_0LC---_1RD1LC_1RA1RE_0RD0RF_1LF0LG_1RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1083_09 : ~halts (TM_from_str "1RB0LA_0LC---_1RE0LD_1LC0LG_1RF0RE_0RA0RD_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1083_10 : ~halts (TM_from_str "1RB0LA_0LC---_1RE0LD_1LC0LG_1RF0RE_0RA1RG_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_1083_11 : ~halts (TM_from_str "1RB0LA_0LC---_1RE1LD_0LE0LC_0RF1RG_1LC0LC_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_1083_12 : ~halts (TM_from_str "1RB0LA_0LC---_1RE1LD_0LE0LC_1RF0LF_1RG0RD_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_1083_13 : ~halts (TM_from_str "1RB0LA_0LC---_1RE1LD_0LE0LC_1RF0LF_1RG1RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_1083_14 : ~halts (TM_from_str "1RB0LA_0LC---_1RE1LD_0LE0LC_1RF1RG_1RG0RD_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
