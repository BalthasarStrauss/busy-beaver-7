(* BEC7_1173.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1173) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1173_00 : ~halts (TM_from_str "1RB0LF_0RC1RA_0RD---_1LE0RC_0LE1LF_1RG1LA_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LA_0LD---_1RE0LC_0RE1RF_1LG1RA_0LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1173_01 : ~halts (TM_from_str "1RB0LF_0RC1RF_1RD---_1RE1RG_1LA0RD_0LA1LE_1RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LF_1LD---_1LE1LG_1RA0LD_0RA1RE_1LE1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1173_02 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0LA1RG_0RB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1173_03 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD1LB_0RE0LD_1LC1RF_0RB1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_1RD1RB_0LE0RD_1RC1LF_0LB1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1173_04 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LF0LF_1LA1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1173_05 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LG_1LB0LB_1RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1173_06 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LE0LD_1LB1LB_1LA---_0RB1RA_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1173_07 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RE1LD_1LC0LA_1RB0RB_1LB0RB_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1173_08 : ~halts (TM_from_str "1RB0LG_0LC1LD_1LF0RD_1RE1LD_0RB0RE_0LA0LC_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1173_09 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LE1LD_1LA0RD_0LF0LG_0LG---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1173_10 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1LG_0LE0RD_1RF1LA_1RD1LF_1LE0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1173_11 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE0RD_1LF1LF_0LA0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1173_12 : ~halts (TM_from_str "1RB0RA_0LB0LC_1RD0RF_1LE0LD_1LF0LD_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1173_13 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1LE0LD_1RF0LG_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1173_14 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LD1LB_1LE---_1RA1LE_0LG0RE_1LD1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1173_15 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE0LG_1LF0RC_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1173_16 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RD0LC_1LE1LG_1RF0LD_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1173_17 : ~halts (TM_from_str "1RB0RA_0LC0RB_1RA1LD_0LE0LG_1LF0LA_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1173_18 : ~halts (TM_from_str "1RB0RA_0LC0RC_0LF1LD_0LE0LG_1LF1LG_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1173_19 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_1RG1RG_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1173_20 : ~halts (TM_from_str "1RB0RA_0RC---_1RD1LG_1LE1LA_1RC0LF_0LE0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1173_21 : ~halts (TM_from_str "1RB0RA_0RC0LB_0LD1LG_1LE---_1LG0LF_0LB0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1173_22 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD1LG_1LE0LD_1RF1LC_1RA1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1173_23 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD---_1LE0LD_1LG1LF_1RE0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1173_24 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD0LB_1LE0LD_1RF1LC_1RA1LF_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
