(* BEC7_1060.v — 8 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1060) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1060_00 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_0LC1LD_1RF---_1LD0RB_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE0RD_0RC1RD_1LF---_1RD0LB_0LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1060_01 : ~halts (TM_from_str "1RB1RG_1LC0RF_---1LD_1LE0LD_0RF0LC_1RA1RA_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_---1RD_1RE0RD_0LF0RC_1LA1LA_0LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1060_02 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LC_0LE1LA_1LF0RB_1RD---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_1RD0RC_0RE1RA_1RF0LB_1LD---_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1060_03 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LC_1RE0LF_1RA1RF_0RE1LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RC_1LE0RF_1LA1LF_0LE1RD_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1060_04 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LC_1RE0RG_1RA1RF_0LA---_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RC_1LE0LG_1LA1LF_0RA---_0LD0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1060_05 : ~halts (TM_from_str "1RB1RG_1RC0RD_0LD---_1LE1RD_1RA0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LD_0RD---_1RE1LD_1LA0LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1060_06 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0LF_0RE0LD_1LC1RE_1LE1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0RF_0LE0RD_1RC1LE_1RE1LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1060_07 : ~halts (TM_from_str "1RB1RG_1RC1RE_0RD---_1LA1RD_1LF0RE_0LF0LA_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LE_0LD---_1RA1LD_1RF0LE_0RF0RA_1RB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
