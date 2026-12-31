(* SBC7_11991.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11991) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=010 d1a=- *)
Lemma sbc7_11991_00 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LD0LD_1RA1LE_1LC0RA_1RE0RG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11991_01 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LD0RD_0LG1LE_0RA---_0RC0LB_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1RD0LD_0RG1RE_0LA---_0LC0RB_1LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_11991_02 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LD1LD_0LE1RE_1LF1LG_0RA0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1RD1RD_0RE1LE_1RF1RG_0LA0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11991_03 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LD1LD_1LE0RE_1RF1LG_---0RA_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1RD1RD_1RE0LE_1LF1RG_---0LA_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11991_04 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LD1LD_1LE0RE_1RF1LG_---0RA_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1RD1RD_1RE0LE_1LF1RG_---0LA_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11991_05 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LD1LD_1LE0RG_1RF1LF_0LB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1RD1RD_1RE0LG_1LF1RF_0RB0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11991_06 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LD1LD_1LE1RE_1LF1LG_0RA0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1RD1RD_1RE1LE_1RF1RG_0LA0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11991_07 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LD1LD_1LE1RE_1LF1LG_1RB0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1RD1RD_1RE1LE_1RF1RG_1LB0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11991_08 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LD1LD_1LE1RG_1RF1LF_0LB0RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1RD1RD_1RE1LG_1LF1RF_0RB0LA_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11991_09 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LG1LD_1LE0RC_1LF1LF_0LB0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1RG1RD_1RE0LC_1RF1RF_0RB0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11991_10 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LG1LD_1LE0RC_1LF1LF_0LB0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1RG1RD_1RE0LC_1RF1RF_0RB0LA_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11991_11 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LG1LD_1LE0RC_1RF1LF_0LB0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1RG1RD_1RE0LC_1LF1RF_0RB0LA_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11991_12 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LG1LD_1LE0RE_1RF1LF_0LB0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1RG1RD_1RE0LE_1LF1RF_0RB0LA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11991_13 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LG1LD_1LE0RE_1RF1LF_0LB0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1RG1RD_1RE0LE_1LF1RF_0RB0LA_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11991_14 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LG1LD_1LE1RE_1LF1LF_0LB0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1RG1RD_1RE1LE_1RF1RF_0RB0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
