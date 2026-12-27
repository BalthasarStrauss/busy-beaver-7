(* BEC7_260.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 260) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_260_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG1LE_1LG1LF_0RA---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_260_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG1LE_1RC0LF_0RB---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_260_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RF_1RA0LE_1LC0LF_0LG0RB_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_260_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LA_0LG1LE_0LF1LA_0LD---_1RB1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_260_04 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA0RC_0RE0LD_1LF0LD_1LG---_1LB0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_260_05 : ~halts (TM_from_str "1RB1LA_1RC0RF_0RD1RF_0RE---_0LE0LA_1RG1RF_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_0LD1LF_0LE---_0RE0RA_1LG1LF_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_260_06 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB0LE_0LF0LG_1RD---_0RE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_260_07 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD---_1LF0LA_1RF0LE_0RF0RG_1LC1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_260_08 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD0RG_0LG0LA_1RC0LF_1LE---_0RC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_260_09 : ~halts (TM_from_str "1RB1LB_0LB1LC_1RD1RG_0RF1RE_1RD0RC_1LB0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RB1RC_1LD1LG_0LF1LE_1LD0LC_1RB0LF_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_260_10 : ~halts (TM_from_str "1RB1LB_0RC0LB_1RD1RE_0RE---_1LF0RA_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RB_1LD1LE_0LE---_1RF0LA_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_260_11 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_1LE1RF_0RA1LF_1LE0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_260_12 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RC_0LE1LD_1RB0LA_1LE1LG_1RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_260_13 : ~halts (TM_from_str "1RB1LB_1RC1LB_1RD0RC_0LD1LE_0LF1LA_0LG0RF_0LA---") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_260_14 : ~halts (TM_from_str "1RB1LB_1RC1RE_0RD0RG_1LA1RD_1LF0RE_0LF1LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LE_0LD0LG_1RA1LD_1RF0LE_0RF1RB_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_260_15 : ~halts (TM_from_str "1RB1LC_0LA1LG_0LD0LE_0LE---_1RF0LG_1RB0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_260_16 : ~halts (TM_from_str "1RB1LC_0LA1RF_0LD0LG_1LE1LG_1RF1LE_0RB0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_260_17 : ~halts (TM_from_str "1RB1LC_0LC0LG_1RE1LD_1LC1LB_1RF0RA_0RF0RE_---0LB") c0.
Proof. solve_bec7_vm 1000%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_260_18 : ~halts (TM_from_str "1RB1LC_0LC1RD_0LC1LA_1LE0RE_0RF1RE_0RG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LD_0RC1RA_1RE0LE_0LF1LE_0LG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_260_19 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0RC_1LA0LF_1RC1LG_1RG---_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_260_20 : ~halts (TM_from_str "1RB1LC_1LA1LG_0LD0LB_0LE1LC_1RF0LE_0RF1RA_---0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_260_21 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0LD_1LE1LD_0LF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_260_22 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD1RC_0RE0LD_0LC1RB_1LC0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD1LC_0LE0RD_0RC1LB_1RC0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_260_23 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0LE_1RA---_1LF0LC_1LA1LF_1RB0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_260_24 : ~halts (TM_from_str "1RB1LC_1LC0RB_0LD1LA_1RA1LE_---1LF_1LC0LG_1LC0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.
