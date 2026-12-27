(* BEC7_841.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 841) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_841_00 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD0RB_0RA0LE_0LD0LF_1LC1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RG_1RD0LB_0LA0RE_0RD0RF_1RC1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_841_01 : ~halts (TM_from_str "1RB1RB_0RC0RG_0RD---_1LE1RC_1LF0LE_0RA1RG_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LG_0LD---_1RE1LC_1RF0RE_0LA1LG_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_841_02 : ~halts (TM_from_str "1RB1RB_1LC0LG_0LE1LD_1LB---_1RF0LE_0RF0RA_1LB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_841_03 : ~halts (TM_from_str "1RB1RB_1RC0LF_1RD1RA_1RE1RG_1LB0RD_0LB1LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RF_1LD1LA_1LE1LG_1RB0LD_0RB1RE_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_841_04 : ~halts (TM_from_str "1RB1RC_0RC0LE_0RD0RA_1LE0RG_1LF0LF_1LB1LA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_0LD0LA_1RE0LG_1RF0RF_1RB1RA_---1RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C F A [1] [1] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_841_05 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA1RD_0RG0LE_1LG1LF_1RB0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_1LA1LD_0LG0RE_1RG1RF_1LB0RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_841_06 : ~halts (TM_from_str "1RB1RD_0RC0RD_0LD---_1LE0RA_1LF1RE_1RG0LF_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LD_0RD---_1RE0LA_1RF1LE_1LG0RF_0RB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_841_07 : ~halts (TM_from_str "1RB1RD_0RC1LA_1LD0RB_0LE0RF_0LA1LE_0LA0RG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C B [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_841_08 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LB_1RE1LB_---0RF_1RG0RF_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RB_1LE1RB_---0LF_1LG0LF_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_841_09 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1RD_0RE1LB_1RG0RF_1RE---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1LD_0LE1RB_1LG0LF_1LE---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_841_10 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LC0LD_1RE1RB_1RA---_0RF0RG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_0RC0RD_1LE1LB_1LA---_0LF0LG_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_841_11 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_0LE1LF_---1RF_1LG0LF_1RB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_841_12 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LE_1LG0LF_1LE1LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_841_13 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE1LF_0LG0LD_1LE0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_841_14 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1RE0RG_0LF0LG_1RA1LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_841_15 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LD0RC_0RB1LE_0LG0LF_0RE---_1LA1LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_841_16 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LD0RC_0RB1LE_0LA1RE_1LB0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_841_17 : ~halts (TM_from_str "1RB1RE_0LB0LC_1RD1RG_0RE1RF_1LC1RE_1LA---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB0RC_1LD1LG_0LE1LF_1RC1LE_1RA---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_841_18 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_1LB1RD_0RF1RF_0LG1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_1RB1LD_0LF1LF_0RG1LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_841_19 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_0LC1LB_0LD1RF_1RA---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1LA0RD_0RC1RB_0RD1LF_1LA---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1001 *)
Lemma bec7_841_20 : ~halts (TM_from_str "1RB1RE_1LC1RB_---1LD_1LA1LE_0LB0RF_0RG0LF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_---1RD_1RA1RE_0RB0LF_0LG0RF_1LA0RE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E C (@nil Sym) (@nil Sym) [1;0;1;1] [1;0;0;1] [1;1;0;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_841_21 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LD0LC_1RE1LC_0RF1RA_1RA1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_0RD0RC_1LE1RC_0LF1LA_1LA1LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_841_22 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD0RD_1RE0LD_0RB1RA_---1RG_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD0LD_1LE0RD_0LB1LA_---1LG_1RE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_841_23 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LC1LD_1RA0RF_0RA1LF_1LC0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_0RC1RD_1LA0LF_0LA1RF_1RC0LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_841_24 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RC_1LA1LF_0LD0LD_1LE1LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
