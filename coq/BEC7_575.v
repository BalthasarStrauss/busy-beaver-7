(* BEC7_575.v — 5 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 575) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_575_00 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LE0RD_---0RE_1RF0LE_0RB1RF_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_1RE0LD_---0LE_1LF0RE_0LB1LF_1LF0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_575_01 : ~halts (TM_from_str "1RB1RG_1RC---_0RD1RF_1LE1RD_0LC0LE_1RA1LF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_0LD1LF_1RE1LD_0RC0RE_1LA1RF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_575_02 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RC_1LE0LD_0RE1RF_0RG0RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LC_1RE0RD_0LE1LF_0LG0LG_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_575_03 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD1RC_1LD1LE_0RF0LE_0LC1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_1LD1LC_1RD1RE_0LF0RE_0RC1LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_575_04 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RF_0RG1LE_1RC0LE_---1RA_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LF_0LG1RE_1LC0RE_---1LA_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
