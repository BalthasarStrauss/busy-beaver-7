(* BEC7_1676.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1676) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1676_00 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0RA_1LE---_1RA0LC_1LA0LG_1LF0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1676_01 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1RE0LG_0LF1LC_1LA1LE_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1676_02 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LF_1LD1LE_0LF1LG_1LA0RC_---0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1676_03 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_0LE1LG_1RC1LE_1LA---_1RD1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1676_04 : ~halts (TM_from_str "1RB1LF_0RC1LB_1LA0LD_1RE1LD_1RC0RE_0LB0LG_---0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1676_05 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LC1RB_1LA0RE_0RD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1RC1LB_1RA0LE_0LD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1676_06 : ~halts (TM_from_str "1RB1LF_1LC0LG_1RD1LC_1RE0RD_0LF1LG_0LA1LE_---1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1676_07 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE1LD_0RB1LC_1RA1LA_1RC0LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1676_08 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_0RG1RF_1LE0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_0LG1LF_1RE0LB_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1676_09 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RE1RD_1LE---_1RA0LF_0LG1LD_1LA0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=10 d1=11 *)
Lemma bec7_1676_10 : ~halts (TM_from_str "1RB1LG_0RC1RC_1LD0RB_1LE0LG_0RA0LF_0RG---_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1676_11 : ~halts (TM_from_str "1RB1LG_1LB0LC_1LD1LA_1RE1LD_0RF0RE_0LB1RD_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1676_12 : ~halts (TM_from_str "1RB1LG_1LC0LB_1RD1LB_1LB0RE_1RF0RE_0LA1RD_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1676_13 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RD1LC_0RE0RD_1LA0RF_0LG1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1676_14 : ~halts (TM_from_str "1RB1LG_1LC1RB_0LD0LC_0RE1RB_1RD0RF_1RA---_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LB_0RD0RC_0LE1LB_1LD0LF_1LA---_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1676_15 : ~halts (TM_from_str "1RB1LG_1LC1RC_1RD1LC_1RE0RD_0LF1LB_0LA1LE_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1676_16 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LD1RC_0RB0LD_---0RF_1RA0RG_1LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_1RD1LC_0LB0RD_---0LF_1LA0LG_1RG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1676_17 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_0LF1RE_1RB1LE_1RD0LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1676_18 : ~halts (TM_from_str "1RB1LG_1RC0RD_1RD---_0RE1RD_1LF1RE_0LA0LF_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LD_1LD---_0LE1LD_1RF1LE_0RA0RF_1LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1676_19 : ~halts (TM_from_str "1RB1LG_1RC1RB_1RD0RC_0RE0LB_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LB_1LD0LC_0LE0RB_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1676_20 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD---_0LF1RE_1RD0RE_1LA1LF_0LC0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1676_21 : ~halts (TM_from_str "1RB1RA_0LC0RB_1LE0RD_1LC1RF_0RD0LE_1LA1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0LB_1RE0LD_1RC1LF_0LD0RE_1RA1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=01 d1=1 *)
Lemma bec7_1676_22 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD1RC_0LE0LD_0RA0LF_1LE0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LA_1RD1LC_0RE0RD_0LA0RF_1RE0RG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D F [0;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1676_23 : ~halts (TM_from_str "1RB1RA_0RC0RD_1LD0RC_0LD0LE_1RF1LE_1RA1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LD_1RD0LC_0RD0RE_1LF1RE_1LA1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1676_24 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_1RF0LE_1RG---_1LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC1RB_1LF0RE_1LG---_1RG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
