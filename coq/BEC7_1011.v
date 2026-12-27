(* BEC7_1011.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1011) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1011_00 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA1RG_0LE0RD_1RF1LG_1RD---_1RE0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1011_01 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LG_0LE---_1RF0LE_0RF1RB_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1011_02 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LG_1LE1LG_1RF0LE_0RF0RB_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1011_03 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0LD_---1LE_0LF1LE_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1011_04 : ~halts (TM_from_str "1RB1LC_1LA1RC_1RD1RG_---0RE_0RF1RE_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LC_1LD1LG_---0LE_0LF1LE_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1011_05 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LE_0LE---_1RF0LG_1RB0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1011_06 : ~halts (TM_from_str "1RB1LC_1LB1RC_1RE1RD_0LD1LA_---0RF_0RG1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LC_1LE1LD_0RD1RA_---0LF_0LG1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1011_07 : ~halts (TM_from_str "1RB1LC_1LC0RB_0LD1LC_1RA0LE_1LF0RE_1LG---_1LC0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1011_08 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0LD_1RF1RE_1LE1LA_0RG0RF_1LG0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=0001 *)
Lemma bec7_1011_09 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD0LE_1LF1LE_0LC0RA_1LA0LG_0RE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1011_10 : ~halts (TM_from_str "1RB1LC_1RC0RG_1RD0RA_1LE1RD_0LF0LE_1RG1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LG_1LD0LA_1RE1LD_0RF0RE_1LG1LD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=10 *)
Lemma bec7_1011_11 : ~halts (TM_from_str "1RB1LC_1RC1LA_0LD0RG_1LE1LD_0LF0LD_0RB---_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E C G [1] [0] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1011_12 : ~halts (TM_from_str "1RB1LD_0RC0RB_1RD0RG_1LE1RD_0LF0LE_0RA1LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LB_1LD0LG_1RE1LD_0RF0RE_0LA1RF_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1011_13 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LA1RC_---0RE_1LF1RE_1LG0LF_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RD_1RA1LC_---0LE_1RF1LE_1RG0RF_1LG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1011_14 : ~halts (TM_from_str "1RB1LD_1LC---_0LD0LB_1RE0LA_1RF1LE_0RG0RF_0LB1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1011_15 : ~halts (TM_from_str "1RB1LD_1RC---_1RD1RG_1LE0RC_0LA0LF_0LE1RE_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_1LD1LG_1RE0LC_0RA0RF_0RE1LE_0LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1011_16 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_---1LC_1LB0LE_0RG1RE_0LA0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1011_17 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RE_1LA1LC_0RC0RD_1LB0LG_1LB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1011_18 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA0RE_1LA1LC_0RC1RF_0LB---_1LB1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1011_19 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LE1RB_1LG0LF_1LE---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1011_20 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RG_1LF0LE_0LF1LE_1RA1LC_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1011_21 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1RF_1LB1LA_1LA0LE_0LA0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1011_22 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1RB_0LA0LE_1LA0LE_0LG1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD1LB_0RA0RE_1RA0RE_0RG1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1011_23 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_---1LE_0RG1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1011_24 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_---1LE_1RB0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
