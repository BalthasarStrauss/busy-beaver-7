(* BEC7_498.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 498) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_498_00 : ~halts (TM_from_str "1RB1RD_1RC1RG_1RD0RF_1LE0RD_0LE0LA_1LA1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LG_1LD0LF_1RE0LD_0RE0RA_1RA1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_498_01 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RC_1RA0LG_1LF0RE_0LF0LD_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD1LC_1LA0RG_1RF0LE_0RF0RD_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_498_02 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RC_1LE1LG_1RA0RF_1LB1RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RB_1RD1LC_1RE1RG_1LA0LF_1RB1LF_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_498_03 : ~halts (TM_from_str "1RB1RE_0RC0RD_1RD---_0RE1LG_1LF0RA_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LD_1LD---_0LE1RG_1RF0LA_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_498_04 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_0LC0RG_1LF0RE_0LF0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_0RC0LG_1RF0LE_0RF0RA_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_498_05 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_1LB1RD_0RE1RF_0LC1RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_1RB1LD_0LE1LF_0RC1LG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_498_06 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_1LB1RD_0RF1LE_---1RG_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_1RB1LD_0LF1RE_---1LG_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_498_07 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_1LB1RD_0RF1RG_0LE1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_1RB1LD_0LF1LG_0RE1LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_498_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1RC_1LE0LD_0RF0LD_1RC1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1LC_1RE0RD_0LF0RD_1LC1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_498_09 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LG0LD_0LE1LB_1RF0LD_1RB1RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_0RG0RD_0RE1RB_1LF0RD_1LB1LA_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_498_10 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_0LC1LB_1RG0RB_1RB1RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1LA0RD_0RC1RB_1LG0LB_1LB1LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_498_11 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_0RA1LB_0RA0RF_1LG0LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_0LA1RB_0LA0LF_1RG0RF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_498_12 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RD_1LA1RG_1LF0RE_0LF0LA_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LD_1RA1LG_1RF0LE_0RF0RA_1RA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_498_13 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RG_0RE---_1LF0RE_0LF0LA_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LG_0LE---_1RF0LE_0RF0RA_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_498_14 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RG_0RE---_1LF0RE_0LF0LA_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LG_0LE---_1RF0LE_0RF0RA_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_498_15 : ~halts (TM_from_str "1RB1RE_1RC1LA_1RD0RC_0LB0RG_0LF1LF_0LA1LE_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_498_16 : ~halts (TM_from_str "1RB1RE_1RC1LD_1RD0RC_1LE1RA_0LG1RF_---0LB_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_498_17 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD1RA_1LB0RG_0LB1LD_1RC---_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD1LA_1RB0LG_0RB1RD_1LC---_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_498_18 : ~halts (TM_from_str "1RB1RF_0RC0RB_1LC0LD_1LA1LE_0LF0RE_1LB1LG_---1LD") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_498_19 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_1LE0LC_1RB0LE_1LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LA_1RE0RC_1LB0RE_1RD0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_498_20 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1LD_0RE---_0RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1RD_0LE---_0LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_498_21 : ~halts (TM_from_str "1RB1RF_1LC0LD_0LE1LD_0LB1RG_1RF0LE_0RF0RA_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_498_22 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LC0LD_1RE1LD_1RA0RA_0RG1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0RC0RD_1LE1RD_1LA0LA_0LG1LA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_498_23 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LC0LD_1RE1RB_1RA---_1RE0RG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0RC0RD_1LE1LB_1LA---_1LE0LG_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_498_24 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LD0LC_1RE0LB_1RF---_0RG1RD_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_0RD0RC_1LE0RB_1LF---_0LG1LD_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.
