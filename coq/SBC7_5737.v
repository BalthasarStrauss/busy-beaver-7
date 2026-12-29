(* SBC7_5737.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5737) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5737_00 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RE1RA_1RF0RF_0RB1RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5737_01 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RE1RA_1RF0RF_0RB1RD_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5737_02 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RE1RA_1RF0RF_0RB1RD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5737_03 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RE1RA_1RF0RF_0RB1RD_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5737_04 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RE1RA_1RF0RF_1LG1RA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5737_05 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LF1LD_0LE---_1RF1LB_0RA0LA_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RG_0RF1RD_0RE---_1LF1RB_0LA0RA_0RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5737_06 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LF1LD_0LE---_1RF1LB_0RA0LA_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RG_0RF1RD_0RE---_1LF1RB_0LA0RA_0RF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5737_07 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LF1LD_0LE---_1RF1LB_0RA0LA_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RG_0RF1RD_0RE---_1LF1RB_0LA0RA_0LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5737_08 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LF1LD_0LE---_1RF1LB_0RA0LA_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RG_0RF1RD_0RE---_1LF1RB_0LA0RA_0LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5737_09 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LF1LD_0LE---_1RF1LB_0RA0LA_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RG_0RF1RD_0RE---_1LF1RB_0LA0RA_1RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5737_10 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LF1LD_0LE---_1RF1LB_0RA0LA_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RG_0RF1RD_0RE---_1LF1RB_0LA0RA_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5737_11 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LF1LD_0LE---_1RF1LB_0RA0LA_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RG_0RF1RD_0RE---_1LF1RB_0LA0RA_1LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_5737_12 : ~halts (TM_from_str "1RB0RE_0LC0LG_0RE0LD_1LB1RD_1RF---_0RA1RF_0RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5737_13 : ~halts (TM_from_str "1RB0RE_0LC0LG_0RF0LD_0LE---_1RC1LB_1LD1RG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RG_0LF0RD_0RE---_1LC1RB_1RD1LG_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5737_14 : ~halts (TM_from_str "1RB0RE_0LC0LG_1LA1LD_0RA---_0RF0LF_1LC1RG_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
