(* SBC7_7737.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7737) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_7737_00 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1RF_1LG1LE_1RF---_0RD0RC_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1LF_1RG1RE_1LF---_0LD0LC_0LD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_7737_01 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1RF_1LG1LE_1RF---_0RD0RC_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1LF_1RG1RE_1LF---_0LD0LC_1LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_7737_02 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1RF_1LG1LE_1RF---_0RD0RC_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1LF_1RG1RE_1LF---_0LD0LC_1LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_7737_03 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1RG_1LF0LE_0RD---_1RA0LB_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1LG_1RF0RE_0LD---_1LA0RB_0LD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7737_04 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LD---_0LE1RE_0LB0RF_0RG0LD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RD---_0RE1LE_0RB0LF_0LG0RD_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7737_05 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LD1LE_0RC0RF_0LB0LG_1RB1RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RD1RE_0LC0LF_0RB0RG_1LB1LF_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7737_06 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LD1LF_0LB0RE_1RB1RE_0LC0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RD1RF_0RB0LE_1LB1LE_0RC0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7737_07 : ~halts (TM_from_str "1RB1LC_1LA1LD_1RB---_0LG0RE_1LF1RE_0LB1RD_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1LB---_0RG0LE_1RF1LE_0RB1LD_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7737_08 : ~halts (TM_from_str "1RB1LC_1LA1LD_1RD---_1LE0LB_1RF1LE_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7737_09 : ~halts (TM_from_str "1RB1LC_1LA1LD_1RD---_1RE0LB_1RF1LE_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7737_10 : ~halts (TM_from_str "1RB1LC_1LA1LD_1RD1LF_0LB0RE_1RB1RE_0LC0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1LD1RF_0RB0LE_1LB1LE_0RC0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7737_11 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD0LD_1LB0RA_0LG1RF_1RC0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_0RD0RD_1RB0LA_0RG1LF_1LC0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7737_12 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD0LG_1LB1LD_---0RF_0RD1RF_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_0RD0RG_1RB1RD_---0LF_0LD1LF_0LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7737_13 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD0LG_1LB1LD_---0RF_0RD1RF_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_0RD0RG_1RB1RD_---0LF_0LD1LF_1RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7737_14 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD0RA_1LB0LA_---0RF_0RG1RF_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_0RD0LA_1RB0RA_---0LF_0LG1LF_1RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
