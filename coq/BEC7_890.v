(* BEC7_890.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 890) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_890_00 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_1LE1LB_0LF---_1LG0RE_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_890_01 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD0RG_1LE1RD_0LA0LE_0RC1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LF_0LD0LG_1RE1LD_0RA0RE_0LC1RA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_890_02 : ~halts (TM_from_str "1RB0LG_0LC1LF_1LF0RD_1RE1LD_0RB0RE_0LA1LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_890_03 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RB_1LE1RD_0RF0LE_1RG1RG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LB_1RE1LD_0LF0RE_1LG1LG_0RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_890_04 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA0RF_0RE1RE_0RF---_1RC1RF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_1RA0LF_0LE1LE_0LF---_1LC1LF_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_890_05 : ~halts (TM_from_str "1RB0LG_1LC0LB_1RD1LA_1RE1LD_0LF0RE_0RC0LA_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_890_06 : ~halts (TM_from_str "1RB0LG_1LC1LA_1LD1LB_0RE0LE_1LB1RF_1LD0RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_890_07 : ~halts (TM_from_str "1RB0LG_1LC1LD_0RE1LA_0LB1LB_0RF1RE_0LA0RE_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_890_08 : ~halts (TM_from_str "1RB0LG_1LC1RB_---1LD_1LA0RE_1RD1RF_---1RD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_---1RD_1RA0LE_1LD1LF_---1LD_0RA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_890_09 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1LG_1RE1LA_1RF1LE_0LD0RF_1LD0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_890_10 : ~halts (TM_from_str "1RB0LG_1RC0RE_0RD---_1RE0RF_1RF0LC_1LA0RE_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LE_0LD---_1LE0LF_1LF0RC_1RA0LE_0RA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_890_11 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB0LE_1RF0RD_1LA---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_890_12 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF0LF_1LA1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_890_13 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1LE_1LA0LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_890_14 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RF0LE_1LD1LB_1RC1RG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_890_15 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LD---_1LE1LD_1RF0LG_0RF1RA_0LE0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_890_16 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RC_1RG0LE_0LF1LA_1LD1LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_890_17 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RF_1LE0LG_1RF0RB_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_890_18 : ~halts (TM_from_str "1RB0RA_0LC0LA_1LE1LD_0LE---_1RF0LG_1RA1LF_1LC0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_890_19 : ~halts (TM_from_str "1RB0RA_0LC0LD_1LE1LD_0LB0RE_1RF1LE_1RG0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F G [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_890_20 : ~halts (TM_from_str "1RB0RA_0LC0LD_1RF1LD_0LE0RF_1LC1LG_1RA1LF_0RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_890_21 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LE1LD_0LC0LB_1LF0RG_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_890_22 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1RA1RE_1LF0LG_1RA1LE_0LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_890_23 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RD0LC_1LE---_1RG0LF_1LE0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_890_24 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RD0LC_1LE1LG_1LF0LD_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
