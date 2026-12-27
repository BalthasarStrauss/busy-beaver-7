(* BEC7_023.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 23) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=1 *)
Lemma bec7_023_00 : ~halts (TM_from_str "1RB---_0LC1RC_0RA1LD_0RD0LE_1RA0LF_0LD1LG_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_023_01 : ~halts (TM_from_str "1RB---_0LC1RF_0LC0LD_1RA1RE_1LC0RE_1RE0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_0RC0RD_1LA1LE_1RC0LE_1LE0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_023_02 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0LG_1RE1LC_1RF0RE_1LB1RE_1LD1LB") c0.
Proof. solve_bec7_vm 1000%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_023_03 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0RC_1RE1RF_1LF1RD_0RG0LF_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD0LC_1LE1LF_1RF1LD_0LG0RF_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_023_04 : ~halts (TM_from_str "1RB---_0RC0RG_0LC1LD_1RE0LD_0RF1RA_1RF1RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_0RC1RD_1LE0RD_0LF1LA_1LF1LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_023_05 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_0RE1LF_1RE1RA_1RF0LG_1RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_0LE1RF_1LE1LA_1LF0RG_1LD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_023_06 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1RF0RF_1LF1RG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_1LF0LF_1RF1LG_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_023_07 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RC_1LE0RC_1LB0LA_1RD0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_023_08 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LD_0RE0LC_1RF1RA_1LD1RG_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RD_0LE0RC_1LF1LA_1RD1LG_1LF0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_023_09 : ~halts (TM_from_str "1RB---_1RC1LG_0LC1RD_0LE0RD_0RB1LF_1LB1LE_1LA0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat F D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_023_10 : ~halts (TM_from_str "1RB0LA_0LB1LC_1RD0RG_1RF0RE_1RC---_1LA1RF_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1RC_1LD0LG_1LF0LE_1LC---_1RA1LF_0LC0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_023_11 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LD1LA_1RF1RE_0RC0RE_1LG---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0RD1RA_1LF1LE_0LC0LE_1RG---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_023_12 : ~halts (TM_from_str "1RB0LB_0RC1RA_1LD1RF_1LE0RE_1RB0LE_---1RG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LA_1RD1LF_1RE0LE_1LB0RE_---1LG_0RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_023_13 : ~halts (TM_from_str "1RB0LC_0RC1RF_0LD1LE_1LE---_1LG1LA_1LA0RF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_023_14 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD1LE_1LE---_1RF0LG_0RF1RA_0LE1RB") c0.
Proof. solve_bec7_vm 1000%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_023_15 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RD0RC_1LE1RC_0LF---_1LA0LE_0RG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LG_0LD0LC_1RE1LC_0RF---_1RA0RE_0LG1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F A [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_023_16 : ~halts (TM_from_str "1RB0LC_1RC1LB_1RD0RC_1LE0RF_1LA0LE_1LE1RG_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_023_17 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LE1LA_0RB0RA_1LF0RG_0LA0LC_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_023_18 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE1LD_1LB1LG_1LA1LE_0RB1RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_023_19 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LB_1LA1RC_1LD0LE_0RG1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0RB_1RA1LC_1RD0RE_0LG1LA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_023_20 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LC_0LB0RD_1RG0LF_1LE---_0LC1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_023_21 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1LC_1LE0LG_1LA1RD_0RB1RA_---0RC") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_023_22 : ~halts (TM_from_str "1RB0LE_1LC1LF_0RD0LB_1RG1RE_1LA---_1RG1LF_0LC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_023_23 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LG1LA_1LA0RD_1LF1LC_1RA---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_023_24 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0LE_0LG1LA_1RF1LE_0RC0RF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
