(* BEC7_1307.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1307) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1307_00 : ~halts (TM_from_str "1RB1RC_1LC---_0RG1RD_0LD1LE_1RA1RF_1LD0RF_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_0LG1LD_0RD1RE_1LA1LF_1RD0LF_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1307_01 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LD1LC_1RA0LE_1LF0RE_1LG---_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1307_02 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LD1LC_1RA0LE_1LG0LF_1RA0RA_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1307_03 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LE0LD_1LB---_1RF0LB_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1307_04 : ~halts (TM_from_str "1RB1RC_1LC1RA_0RD0LC_0LB1RE_1RF---_0RG1RB_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LA_0LD0RC_0RB1LE_1LF---_0LG1LB_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1307_05 : ~halts (TM_from_str "1RB1RD_0LC---_1RE1LD_1LC0LG_1RF0RE_1RA1RE_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1307_06 : ~halts (TM_from_str "1RB1RD_0LC1RD_1RA1LB_0RC0LE_1RF1LE_0LG0RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1307_07 : ~halts (TM_from_str "1RB1RD_1RC---_1LD0RA_1LE1RA_1RB0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_1RD0LA_1RE1LA_1LB0LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1307_08 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LG0LF_1LA1LD_1LF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1307_09 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_1LG0LF_---1LD_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1307_10 : ~halts (TM_from_str "1RB1RD_1RC1RB_0LA0RB_1LE---_0RG0LF_0LE1LD_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LB_0RA0LB_1RE---_0LG0RF_0RE1RD_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1307_11 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LA1RC_1LE0RD_0LE1LA_0RC0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_0RA1LC_1RE0LD_0RE1RA_0LC0LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1307_12 : ~halts (TM_from_str "1RB1RE_0RC---_0LC1LD_1RA1RG_0RF0RG_0LD1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_0RC1RD_1LA1LG_0LF0LG_0RD1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1307_13 : ~halts (TM_from_str "1RB1RE_0RC1LA_1RD1LC_0LB0RD_1LG1LF_---0LG_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1307_14 : ~halts (TM_from_str "1RB1RE_1LC---_1LF0LD_0RE1LC_0LB0RD_1RA0LG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1307_15 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RA0LD_0LC1LB_1RB1RC_0LG1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RF_1LA0RD_0RC1RB_1LB1LC_0RG1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1307_16 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LC1LD_1RA1LG_0RA1LF_1LC0RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_0RC1RD_1LA1RG_0LA1RF_1RC0LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1307_17 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RG_0RE1RD_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LG_0LE1LD_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1307_18 : ~halts (TM_from_str "1RB1RE_1RC0RG_0RD---_1LE1RD_0LF0LE_1RA0RD_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LG_0LD---_1RE1LD_0RF0RE_1LA0LD_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1307_19 : ~halts (TM_from_str "1RB1RF_0LC1RE_0RD1RC_1LA1RD_1RD---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LE_0LD1LC_1RA1LD_1LD---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1307_20 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD1RA_1LE0RE_1RB0LE_1RB0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD1LA_1RE0LE_1LB0RE_1LB0LD_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1307_21 : ~halts (TM_from_str "1RB1RF_1LC---_1RA1RD_1LE0RD_0LE1LC_0RG1LF_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1LA1LD_1RE0LD_0RE1RC_0LG1RF_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1307_22 : ~halts (TM_from_str "1RB1RF_1LC0LB_0RA0RD_---1LE_1LB1RG_1RD1LE_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RB_0LA0LD_---1RE_1RB1LG_1LD1RE_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1307_23 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RA0LD_0LE0RD_1LB0LD_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LA0RD_0RE0LD_1RB0RD_1LB1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1307_24 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_0LC1LB_0LD1RA_1RB0RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_0RC1RB_0RD1LA_1LB0LG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
