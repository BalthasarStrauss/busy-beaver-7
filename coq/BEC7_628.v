(* BEC7_628.v — 14 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 628) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_628_00 : ~halts (TM_from_str "1RB1RF_1RC1RC_0RD1LA_0RE1RD_1LF---_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LC_0LD1RA_0LE1LD_1RF---_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_628_01 : ~halts (TM_from_str "1RB1RG_0LC---_1LE1RD_0RC0RG_1LF1RE_0RC0LF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1RE1LD_0LC0LG_1RF1LE_0LC0RF_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_628_02 : ~halts (TM_from_str "1RB1RG_0LC0LE_1LD1RC_0LD1LA_0RC1RF_1RE---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RE_1RD1LC_0RD1RA_0LC1LF_1LE---_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_628_03 : ~halts (TM_from_str "1RB1RG_0LC0RB_1LD1LB_0LE1LC_0LF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_628_04 : ~halts (TM_from_str "1RB1RG_0RC0LB_0LD1RD_0RE0RG_1LF---_1LB1RF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_0RD1LD_0LE0LG_1RF---_1RB1LF_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_628_05 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD0RC_0LD0LE_1LF1RF_0RA0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD0LC_0RD0RE_1RF1LF_0LA0RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_628_06 : ~halts (TM_from_str "1RB1RG_0RC0RD_0RD0LE_1RE0RA_1LF1RD_1LC0LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LD_0LD0RE_1LE0LA_1RF1LD_1RC0RF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_628_07 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_1LE1LF_0RF0LE_1LD1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD0LA_1RE1RF_0LF0RE_1RD1LB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_628_08 : ~halts (TM_from_str "1RB1RG_0RC1RB_1RD---_1LE1RD_0LF0LE_1RA1LF_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1LD---_1RE1LD_0RF0RE_1LA1RF_0RG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_628_09 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1LD_1RB0LD_0RA1RF_1LG0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_---1RD_1LB0RD_0LA1LF_1RG0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_628_10 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD1RC_0LE0LD_1RF1LD_0RA1RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD1LC_0RE0RD_1LF1RD_0LA1LC_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_628_11 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RC_0RE0LD_0LC1RF_1LF1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LC_0LE0RD_0RC1LF_1RF1LB_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_628_12 : ~halts (TM_from_str "1RB1RG_1RC1RA_0LD0RA_1RC1LE_1LF0LE_0RB0RD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_0RD0LA_1LC1RE_1RF0RE_0LB0LD_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_628_13 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0LC_0LE1LC_0RA---_1LA1RG_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0RC_0RE1RC_0LA---_1RA1LG_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.
