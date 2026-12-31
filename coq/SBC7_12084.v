(* SBC7_12084.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12084) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12084_00 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RA1LD_1LE0LD_1RF1LG_---0RA_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0LA1RD_1RE0RD_1LF1RG_---0LA_1LC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=01 *)
Lemma sbc7_12084_01 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RB0LD_0LE---_1RF1LB_1LE0RG_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0LB0RD_0RE---_1LF1RB_1RE0LG_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12084_02 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RD1LD_0RE1LG_1LC0RF_1RA0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0LD1RD_0LE1RG_1RC0LF_1LA0RE_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12084_03 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RF1LD_1LE---_1RF1LF_0LG0RA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0LF1RD_1RE---_1LF1RF_0RG0LA_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12084_04 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RF1LD_1LE0LD_1RF1LG_---0RA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0LF1RD_1RE0RD_1LF1RG_---0LA_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12084_05 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RG1LD_0LE---_1RF1LG_1LE0RA_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0LG1RD_0RE---_1LF1RG_1RE0LA_1RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12084_06 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RG1LD_1LE---_1RF1LF_0LG0RA_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0LG1RD_1RE---_1LF1RF_0RG0LA_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12084_07 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RG1LD_1LE---_1RF1LG_0LG0RA_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0LG1RD_1RE---_1LF1RG_0RG0LA_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12084_08 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RG1LD_1LE0LC_1RF1LG_---0RA_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0LG1RD_1RE0RC_1LF1RG_---0LA_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12084_09 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RG1LD_1LE0LC_1RF1LG_---0RA_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0LG1RD_1RE0RC_1LF1RG_---0LA_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12084_10 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RG1LD_1LE0LC_1RF1LG_---0RA_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0LG1RD_1RE0RC_1LF1RG_---0LA_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12084_11 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RG1LD_1LE0LD_1RF1LG_---0RA_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0LG1RD_1RE0RD_1LF1RG_---0LA_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12084_12 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RG1LD_1LE0LD_1RF1LG_---0RA_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0LG1RD_1RE0RD_1LF1RG_---0LA_1LC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12084_13 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RG1LD_1LE1LC_1RF1LG_---0RA_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0LG1RD_1RE1RC_1LF1RG_---0LA_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12084_14 : ~halts (TM_from_str "1RB1RF_1LC1LF_1LB1LD_1RC0LE_1RC---_1RA0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1RB1RD_1LC0RE_1LC---_1LA0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
