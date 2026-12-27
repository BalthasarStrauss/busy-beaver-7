(* BEC7_1737.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1737) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1737_00 : ~halts (TM_from_str "1RB0RA_1RC---_0LD0RG_0LD0LE_1LF1LE_1RG0LD_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1737_01 : ~halts (TM_from_str "1RB0RA_1RC0LA_1RD1LE_0LC0RA_1LC0LF_1LG0LD_1LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1737_02 : ~halts (TM_from_str "1RB0RA_1RC0LC_1LD1LF_---0LE_1RF0LB_1RA1LG_1LF1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1737_03 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD1RG_1LE1LD_1LF0LE_1RA1LE_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1737_04 : ~halts (TM_from_str "1RB0RA_1RC0RE_1RD0LD_1RE1LC_0LF---_1RA1LG_1LF1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1737_05 : ~halts (TM_from_str "1RB0RB_0LC0LB_1RE1LD_1LC0LF_0RF0RE_0RG1RA_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1737_06 : ~halts (TM_from_str "1RB0RB_0LC0RB_1RA1LD_0LE1LD_1RA0LF_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_1737_07 : ~halts (TM_from_str "1RB0RB_0LC1RD_1RA1LB_0RA1LE_1RF0LE_0RF0LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1737_08 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LD1LC_1RA1LE_0LF0LA_1RG---_1RG0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1737_09 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LD0LD_1LE1LG_0LF1LE_1RA0RB_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1737_10 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RE1LD_1LB1LE_1LF1RC_0RA0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_1LE1RD_1RB1RE_1RF1LC_0LA0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1737_11 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD0LC_1RE0RG_0RF---_0RD1RA_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD0RC_1LE0LG_0LF---_0LD1LA_1RB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1737_12 : ~halts (TM_from_str "1RB0RB_1LC1RA_0RD0LC_0LB1RE_1RF1RG_0LE0RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0LD0RC_0RB1LE_1LF1LG_0RE0LC_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1737_13 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1LA1LE_1LD1RF_0RG0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1RA1RE_1RD1LF_0LG0LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1737_14 : ~halts (TM_from_str "1RB0RB_1LC1RB_0LD0LC_0LE0RA_1RF0RG_1RE---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_0RD0RC_0RE0LA_1LF0LG_1LE---_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=0001 *)
Lemma bec7_1737_15 : ~halts (TM_from_str "1RB0RB_1RC0RG_1RD0RA_1LE1RA_0LB0LF_1LB0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LG_1LD0LA_1RE1LA_0RB0RF_1RB0RF_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1737_16 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0LC_0RE1RD_1LF1RF_1LC1RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD0RC_0LE1LD_1RF1LF_1RC1LG_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1737_17 : ~halts (TM_from_str "1RB0RC_0LA1RF_0LD0RG_1LE0LE_1LA0LD_0RF0RA_---1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E F B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1737_18 : ~halts (TM_from_str "1RB0RC_0LC---_0LD1LC_1RE0LC_0RF1RA_1LD0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_0RD1RC_1LE0RC_0LF1LA_1RD0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1737_19 : ~halts (TM_from_str "1RB0RC_0LC---_1RG0RD_1RE1RC_0RF0LE_1LG1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LG0LD_1LE1LC_0LF0RE_1RG1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1737_20 : ~halts (TM_from_str "1RB0RC_1LC---_1LE0LD_1LC0LB_1RF1LE_1RG0RF_0LG0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1737_21 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE1RD_---1RC_1LF1RE_0LG0LF_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE1LD_---1LC_1RF1LE_0RG0RF_1LB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1737_22 : ~halts (TM_from_str "1RB0RC_1LC1RB_0LD0LC_0RE1LD_1RF0LB_0RA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_0RD0RC_0LE1RD_1LF0RB_0LA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1737_23 : ~halts (TM_from_str "1RB0RC_1RC0RC_1LD0RA_0LE1LB_1RF1LF_0LG---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1737_24 : ~halts (TM_from_str "1RB0RC_1RC1LC_0LD0RA_0LE1LB_1LF0RG_0RD1LE_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E A C [1] [0] [0;1] [1;1] 5000%N. Qed.
