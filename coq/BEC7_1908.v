(* BEC7_1908.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1908) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1908_00 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0RD_1LE1RD_---1RF_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1LD0LD_1RE1LD_---1LF_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1908_01 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LC0LA_1LE0RE_1RF1RE_0RG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RC0RA_1RE0LE_1LF1LE_0LG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1908_02 : ~halts (TM_from_str "1RB1LA_1RC1RE_0LD---_0LD1LA_0RA1RF_1LD0RG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_0RD---_0RD1RA_0LA1LF_1RD0LG_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1908_03 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD1RA_1LE1RD_0LC0LE_1LC0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD1LA_1RE1LD_0RC0RE_1RC0LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1908_04 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD1RC_1LE0RC_0LE1LF_0LB1LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_0LD1LC_1RE0LC_0RE1RF_0RB1RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1908_05 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD1RG_1RE1RD_1LA0RA_0RE0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD1LG_1LE1LD_1RA0LA_0LE0RB_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1908_06 : ~halts (TM_from_str "1RB1LB_1RC1LD_0LA0RC_0LE1LB_1RB0LF_---1LG_1LE1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1908_07 : ~halts (TM_from_str "1RB1LC_0LA1LE_1LD0LA_1RE0LG_1RF0LE_0RF1RA_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1908_08 : ~halts (TM_from_str "1RB1LC_0LA1LF_0LD0LE_0LE---_1RA0LF_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_1908_09 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LF_0RD0RE_1RB0RG_0RB0LC_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D E [1] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1908_10 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LF_0RG0RE_1RB0RA_1LC0LC_0RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1908_11 : ~halts (TM_from_str "1RB1LC_0LB1LA_1RD1LF_0RE1RD_1LA---_1LB0RG_0RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB1RA_1LD1RF_0LE1LD_1RA---_1RB0LG_0LF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1908_12 : ~halts (TM_from_str "1RB1LC_1LA---_1RD1LC_1RE0RD_0LF1LA_0LG1LE_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1908_13 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA1RF_0LE0RB_1LF1RA_1LG0LA_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1;0] [0;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1908_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LD_1RE1LD_---0LF_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1908_15 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA1LF_0RE0RB_0LF1RA_1LG---_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA1RF_0LE0LB_0RF1LA_1RG---_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1908_16 : ~halts (TM_from_str "1RB1LC_1LC0RB_0LD1LA_1RA1LE_---1LF_1LC0LG_0RB0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1908_17 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0LB_0LE1LD_1RF0LF_1RG0LA_1RD0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1908_18 : ~halts (TM_from_str "1RB1LC_1RC0LE_1LA1LD_0RA1RF_1LB1LE_---0RG_0RF1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1908_19 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LA0LC_1RE0RF_1RG1RD_1RE0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LD_1RA0RC_1LE0LF_1LG1LD_1LE0LC_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1908_20 : ~halts (TM_from_str "1RB1LC_1RC1LE_1LD0RF_---1RB_1LB0LE_1RG0RC_0LA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E F G [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1908_21 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LA_0LG0LE_1LF1RG_0RC1LE_---0LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1908_22 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LC_1LA0LE_0RB0LF_1RD1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1908_23 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LA1RC_---0RE_1LF1RE_0LG0LF_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RD_1RA1LC_---0LE_1RF1LE_0RG0RF_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1908_24 : ~halts (TM_from_str "1RB1LD_1LC---_1LE0RD_1RC1RD_1RG0LF_0LE1LF_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_1RE0LD_1LC1LD_1LG0RF_0RE1RF_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
