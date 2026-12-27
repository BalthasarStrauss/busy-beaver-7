(* BEC7_005.v — 8 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 5) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_005_00 : ~halts (TM_from_str "1RB1RF_1LC0LB_1LD1LB_0RE---_1LF1RE_1RA1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RB_1RD1RB_0LE---_1RF1LE_1LA1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_005_01 : ~halts (TM_from_str "1RB1RF_1RC0RF_1RD0RE_0LC---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LF_1LD0LE_0RC---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_005_02 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD0LC_1LE1RF_1LC1RE_---0RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1LC_0LD0RC_1RE1LF_1RC1LE_---0LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_005_03 : ~halts (TM_from_str "1RB1RG_0LC---_0RD1RC_1LE1RA_1LF0RF_1RC0LF_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0LD1LC_1RE1LA_1RF0LF_1LC0RF_1LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_005_04 : ~halts (TM_from_str "1RB1RG_0LC---_0RD1RC_1LE1RD_0LF0LE_1RA1LF_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0LD1LC_1RE1LD_0RF0RE_1LA1RF_0RG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_005_05 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD1RC_0LE0LD_0RA0LF_1LE1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LG_1RD1LC_0RE0RD_0LA0RF_1RE1LE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_005_06 : ~halts (TM_from_str "1RB1RG_1LC0LB_1RD0LC_0RE1RA_1RE0RF_1LB1RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RB_1LD0RC_0LE1LA_1LE0LF_1RB1LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_005_07 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RC_0RE0LD_1LC1RF_1RA0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD1LC_0LE0RD_1RC1LF_1LA0LA_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
