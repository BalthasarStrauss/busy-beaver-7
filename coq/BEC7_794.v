(* BEC7_794.v — 4 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 794) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_794_00 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0LC1LB_1LD0RF_1RB1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LE0RD_0RC1RB_1RD0LF_1LB1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_794_01 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD1RC_1LE1RA_1LF0RE_0LF1LB_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD1LC_1RE1LA_1RF0LE_0RF1RB_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_794_02 : ~halts (TM_from_str "1RB1RG_1RC1RA_0LD1LF_0LF0LE_1LB1LD_0LE0RB_1LD---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat F B (@nil Sym) (@nil Sym) [1;1;0] [0;1;0] [0;1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_794_03 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD0RC_0LD0LE_1LF0RB_1RG1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LE_1RD0LC_0RD0RE_1RF0LB_1LG1RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
