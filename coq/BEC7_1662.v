(* BEC7_1662.v — 17 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1662) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1662_00 : ~halts (TM_from_str "1RB1RF_1RC1LG_1LD---_1RF1LE_1LD0LE_1RA0RF_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1662_01 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD0RC_0RB1LE_1LD0LE_0RG0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD0LC_0LB1RE_1RD0RE_0LG0LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1662_02 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD0RE_1LA1LB_---1RD_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD0LE_1RA1RB_---1LD_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1662_03 : ~halts (TM_from_str "1RB1RG_0LB0LC_1LD1RF_1LE1RD_0RC0LE_---0RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB0RC_1RD1LF_1RE1LD_0LC0RE_---0LG_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1662_04 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD1RF_1LE1RD_0LE1LA_0RE---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1LC_0LD1LF_1RE1LD_0RE1RA_0LE---_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1662_05 : ~halts (TM_from_str "1RB1RG_0LC1LA_0RE1LD_1LC0LD_---1RF_0RB1RD_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RA_0LE1RD_1RC0RD_---1LF_0LB1LD_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1662_06 : ~halts (TM_from_str "1RB1RG_0RC0LB_0LD1RC_0RE1RD_1LF0RA_1LB1LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_0RD1LC_0LE1LD_1RF0LA_1RB1RD_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1662_07 : ~halts (TM_from_str "1RB1RG_0RC0LB_0LD1RC_0RE1RD_1LF0RA_1LB1RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_0RD1LC_0LE1LD_1RF0LA_1RB1LD_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1662_08 : ~halts (TM_from_str "1RB1RG_0RC0LB_0LD1RD_0RE1RD_1LF0RA_1LB1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_0RD1LD_0LE1LD_1RF0LA_1RB1RD_0RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1662_09 : ~halts (TM_from_str "1RB1RG_0RC0RG_0LD---_0RE0LD_1LF1RB_1LD1RF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LG_0RD---_0LE0RD_1RF1LB_1RD1LF_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1662_10 : ~halts (TM_from_str "1RB1RG_0RC0RG_0LD---_1LE0RD_0LE0LF_1RA1RD_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LG_0RD---_1RE0LD_0RE0RF_1LA1LD_1RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1662_11 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RF_0LD1LA_0RC---_0RD1RC_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1LF_0RD1RA_0LC---_0LD1LC_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1662_12 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD1RC_0RB0LD_0LF0RA_1RA0RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD1LC_0LB0RD_0RF0LA_1LA0LF_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1662_13 : ~halts (TM_from_str "1RB1RG_1RC0RE_0RD---_1LE0RD_0LE0LF_1RA1LF_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LE_0LD---_1RE0LD_0RE0RF_1LA1RF_1LE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1662_14 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD---_1RG0RB_1LF0LB_1LD0LF_1RA0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1662_15 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RF_1LA1LE_1RC0LE_1LC1RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LF_1RA1RE_1LC0RE_1RC1LA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1662_16 : ~halts (TM_from_str "1RB1RG_1RC1RD_0LD---_0RE0RC_1LF1RE_0LF1LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LD_0RD---_0LE0LC_1RF1LE_0RF1RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
