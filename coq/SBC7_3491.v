(* SBC7_3491.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3491) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3491_00 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD0RF_0LA0LD_1RA1LC_0LE1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1RD0LF_0RA0RD_1LA1RC_0RE1LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3491_01 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD0RF_0LA0LG_1LC1LC_1RB0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1RD0LF_0RA0RG_1RC1RC_1LB0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3491_02 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD0RF_0LA0LG_1LC1LC_1RB0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1RD0LF_0RA0RG_1RC1RC_1LB0LF_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3491_03 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD0RF_0LA0LG_1LC1LC_1RB1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1RD0LF_0RA0RG_1RC1RC_1LB1RB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3491_04 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD0RF_0LA0LG_1RA1LC_0LE1RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1RD0LF_0RA0RG_1LA1RC_0RE1LA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_3491_05 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD0RG_0LA0LD_1LF1LC_0RG---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1RD0LG_0RA0RD_1RF1RC_0LG---_0RE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_3491_06 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD0RG_0LA0LD_1LF1LC_1RE---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1RD0LG_0RA0RD_1RF1RC_1LE---_0RE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3491_07 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD0RG_0LA0LD_1RF1LC_0LG---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1RD0LG_0RA0RD_1LF1RC_0RG---_0RE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3491_08 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD0RG_0LA0LD_1RF1LC_1RB---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1RD0LG_0RA0RD_1LF1RC_1LB---_0RE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3491_09 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD0RG_0LA0LD_1RF1LC_1RB---_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1RD0LG_0RA0RD_1LF1RC_1LB---_0RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3491_10 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD0RG_1RB---_1LF1LG_0LA1LF_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1RD0LG_1LB---_1RF1RG_0RA1RF_0LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3491_11 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD0RG_1RD0RE_1LF1RB_0LB0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3491_12 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1LF_0LA0RF_1LD0LC_0RB1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_3491_13 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1LG_0LA0RF_1RF1LD_0RD0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_3491_14 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1LG_0LA0RF_1RF1RC_0RD0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.
