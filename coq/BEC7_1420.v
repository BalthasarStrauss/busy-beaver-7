(* BEC7_1420.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1420) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1420_00 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LC_0RA0RE_0RF0LB_1RG1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RC_0LA0LE_0LF0RB_1LG1LD_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1420_01 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0RD_1LE0RA_1LF1RE_0RG0LF_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0LD0LD_1RE0LA_1RF1LE_0LG0RF_0RC1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1420_02 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_1RB0LF_1LE1LD_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1420_03 : ~halts (TM_from_str "1RB1RE_1LC0LB_0RA1RD_1LB1RD_1LA0RF_0RG---_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_0LA1LD_1RB1LD_1RA0LF_0LG---_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1420_04 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RD1LB_1RA0RD_1RA1LF_0LG0LE_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1420_05 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RD1LB_0LE0RD_1RA1LF_0LG0LC_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1420_06 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LD1LC_1RA0LE_1LF0RF_1LG0LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1420_07 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LD0LC_1RE1LC_0RF0RG_1RA0RE_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1420_08 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LD0LC_1LE0LB_0RF0LE_1RA1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_0RD0RC_1RE0RB_0LF0RE_1LA1LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1420_09 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RB_0RF1RG_---1RG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LB_0LF1LG_---1LG_0RD1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1420_10 : ~halts (TM_from_str "1RB1RE_1RC---_0RD0RG_0RE1RD_1LF0RA_1LG1RF_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_0LD0LG_0LE1LD_1RF0LA_1RG1LF_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1420_11 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RD_1LA1RG_1LF0RE_0LF0LA_0LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LD_1RA1LG_1RF0LE_0RF0RA_0RG1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1420_12 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LB0RG_1LA1RD_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RD_1RB0LG_1RA1LD_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1420_13 : ~halts (TM_from_str "1RB1RF_0LC0RD_1LE1RD_0RC---_0RA1LG_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LD_1RE1LD_0LC---_0LA1RG_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1420_14 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RC_0LD1LE_1RA1RC_0RG0RB_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LC_0RD1RE_1LA1LC_0LG0LB_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1420_15 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA1RC_1LE---_1LE1RC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA1LC_1RE---_1RE1LC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1420_16 : ~halts (TM_from_str "1RB1RF_0RC1LA_0RD---_1LE0RE_1RD1RA_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RA_0LD---_1RE0LE_1LD1LA_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1420_17 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE1RG_0LE0LA_1LE0RF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE1LG_0RE0RA_1RE0LF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1420_18 : ~halts (TM_from_str "1RB1RF_1LC---_0RC0RD_1LE1RD_1LA0LF_1LG1LF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1420_19 : ~halts (TM_from_str "1RB1RF_1LC---_1RA1RD_1LE0RD_0LE1LC_0RG1RD_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1LA1LD_1RE0LD_0RE1RC_0LG1LD_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1420_20 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_0LC1LB_1RA1LG_1RB1RE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0RD_0RC1RB_1LA1RG_1LB1LE_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1420_21 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RD0LD_0LE1LB_1LF0LD_1RG---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1LD0RD_0RE1RB_1RF0RD_1LG---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1420_22 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LD0LD_1RE0LC_1LF0RE_1LG0RD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1RD0RD_1LE0RC_1RF0LE_1RG0LD_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1420_23 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LD1LC_1LE---_1RB0RE_1RE1LG_1LF0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1420_24 : ~halts (TM_from_str "1RB1RF_1LC1RB_0RD0LC_0LB1RE_0RA0RG_0LE---_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_0LD0RC_0RB1LE_0LA0LG_0RE---_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.
