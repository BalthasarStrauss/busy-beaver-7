(* BEC7_1562.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1562) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=11 *)
Lemma bec7_1562_00 : ~halts (TM_from_str "1RB0LC_1LA---_0RD0RC_1RE1RD_1LF1RC_0RA1LG_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_0LD0LC_1LE1LD_1RF1LC_0LA1RG_0RF0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D G F [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1562_01 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB0LA_1LC1RE_1RD0RF_0LF0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB0RA_1RC1LE_1LD0LF_0RF0LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1562_02 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD1LC_0RD0RB_0LF1LA_1RD0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1562_03 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LD_0LE---_1LA1LE_0LA0RG_1RG0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1562_04 : ~halts (TM_from_str "1RB0LC_1LC0RC_0LD1RC_1RG0RE_1LF1RE_1LD0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LC_0RD1LC_1LG0LE_1RF1LE_1RD0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1562_05 : ~halts (TM_from_str "1RB0LC_1LC1RA_---1LD_1RD0RE_1LF1RE_1RG0LF_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_---1RD_1LD0LE_1RF1LE_1LG0RF_0RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1562_06 : ~halts (TM_from_str "1RB0LC_1LC1RD_0RE0RB_0RB1RG_1LF1RE_0LA0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_0LE0LB_0LB1LG_1RF1LE_0RA0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1562_07 : ~halts (TM_from_str "1RB0LD_0LB1RC_0LD1RF_0LA1LE_1LA0RG_1RB---_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1LC_0RD1LF_0RA1RE_1RA0LG_1LB---_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1562_08 : ~halts (TM_from_str "1RB0LD_0LC0RE_0LF0RD_1LA1RB_0RB0LD_1LG---_1RD0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1562_09 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LF1LA_1LE---_0LB0LE_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1562_10 : ~halts (TM_from_str "1RB0LD_1LC0RE_---1LD_1LA0LA_0RG0RF_1RB1RF_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_---1RD_1RA0RA_0LG0LF_1LB1LF_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1562_11 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LD0RC_0RA1LE_1RG1LA_---0LB_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1562_12 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_0LA1LC_0LA1LF_1RF1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_0RA1RC_0RA1RF_1LF1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1562_13 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RB_0LA1LE_1RF1LD_0RG0RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LB_0RA1RE_1LF1RD_0LG0LD_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1562_14 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1LG_1LA1LE_1LA1LC_0RB1RA_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1562_15 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD---_1LE0RD_0LB1LE_---1LG_1RE0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1562_16 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LA0RC_0LF1LE_1LF0LG_1LA1LF_---1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1562_17 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1RC1RF_0RG---_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1LC1LF_0LG---_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1562_18 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LG1LC_0LF0RE_1RA1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RG1RC_0RF0LE_1LA1LB_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1562_19 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LG1LC_1RC1RF_0LF1RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RG1RC_1LC1LF_0RF1LA_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1562_20 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1RA1LB_1LA0LG_0RB1RA_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1562_21 : ~halts (TM_from_str "1RB0LE_0LC1LG_1LA0RD_1RC0RD_1LF---_1LA0LB_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1562_22 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1LC_1LA0RD_0LC---_0RG0LE_1LG0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1562_23 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD1RC_1LA0RC_0LA1LD_1RG0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1LD1LC_1RA0LC_0RA1RD_1LG0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1562_24 : ~halts (TM_from_str "1RB0LE_1LC1LG_0LD0LB_1LE0RB_1RF1LE_0RA0RF_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
