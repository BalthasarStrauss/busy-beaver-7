(* BEC7_062.v — 5 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 62) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_062_00 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD0RC_0LD0LE_1RF1LG_1RB---_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD0LC_0RD0RE_1LF1RG_1LB---_0LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_062_01 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1RC_1LE0LD_0RF0RD_0RG1RF_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RD1LC_1RE0RD_0LF0LD_0LG1LF_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_062_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD1RC_1LE0LD_1LF0RD_0RA0RC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD1LC_1RE0RD_1RF0LD_0LA0LC_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_062_03 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_0LC1LB_1RB1RF_0LD1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE0RD_0RC1RB_1LB1LF_0RD1LC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_062_04 : ~halts (TM_from_str "1RB1RG_1RC1RA_1RD0RA_0LD1LE_1RB1LF_---0LE_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_1LD0LA_0RD1RE_1LB1RF_---0RE_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
