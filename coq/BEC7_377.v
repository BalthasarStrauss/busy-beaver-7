(* BEC7_377.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 377) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_377_00 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RE0LD_1LB0LE_1LF0LF_1RA1LE_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=10 *)
Lemma bec7_377_01 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RD_0RF1LE_1LD0LE_1LA0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD0LD_0LF1RE_1RD0RE_1RA0LG_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_377_02 : ~halts (TM_from_str "1RB0RB_0LC0RA_1LD1LC_1RE1LF_---1RB_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 1000%N 4%nat C B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_377_03 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LD1RC_0RE0LD_1LC1RA_0RG1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LF_1RD1LC_0LE0RD_1RC1LA_0LG1LB_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_377_04 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD0LC_1RE0RG_0RF---_1LC1RD_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD0RC_1LE0LG_0LF---_1RC1LD_1RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_377_05 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD0LC_1RE0RG_1RF---_1LD1LA_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD0RC_1LE0LG_1LF---_1RD1RA_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_377_06 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RD0LD_1LE1RF_0RA0LE_1RD0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LG_1LD0RD_1RE1LF_0LA0RE_1LD0LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_377_07 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD0LG_1RF1LE_0LE0LC_---1RB_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD0RG_1LF1RE_0RE0RC_---1LB_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E C [1] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_377_08 : ~halts (TM_from_str "1RB0RB_1RC1LC_1LD1RA_1RF0LE_1LA0LE_0RE0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RC_1RD1LA_1LF0RE_1RA0RE_0LE0LG_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_377_09 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0LC_0RE1RD_1LF1RF_1LC1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD0RC_0LE1LD_1RF1LF_1RC1LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_377_10 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1RC_1LE0RD_0LE0LF_1RG1LF_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD1LC_1RE0LD_0RE0RF_1LG1RF_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_377_11 : ~halts (TM_from_str "1RB0RC_0LC0RB_1LD1RC_1RG1RE_1LF0RE_0LF0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LB_1RD1LC_1LG1LE_1RF0LE_0RF0RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=001 *)
Lemma bec7_377_12 : ~halts (TM_from_str "1RB0RC_0LC1LB_0RG1LD_0LE1LD_1LF---_1RA0LD_0RA1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D G F [1] [1] [0;0;1] [0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_377_13 : ~halts (TM_from_str "1RB0RC_0LC1LB_1RF1LD_0LE1LA_0LF0LG_1RG---_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_377_14 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RE1LA_---0LB_1RF1LE_0LG0RF_0RC1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_377_15 : ~halts (TM_from_str "1RB0RC_1RC1LC_0LD0RA_0LE1LB_1LF0RG_1RC1LE_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E A C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_377_16 : ~halts (TM_from_str "1RB0RC_1RC1LF_1LD0RA_1RB0LE_0LF1LC_1LB0RG_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_377_17 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD0RA_1LE---_1LF0LG_1RA1LE_0RG0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_377_18 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD0RC_0LD0LE_0LA0RF_1LA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LF_1RD0LC_0RD0RE_0RA0LF_1RA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_377_19 : ~halts (TM_from_str "1RB0RD_0LC---_1RB1RD_1LE0RC_1LF1RE_0RG0LF_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1LB1LD_1RE0LC_1RF1LE_0LG0RF_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_377_20 : ~halts (TM_from_str "1RB0RD_1LC0LB_0RC1RA_1LE0RF_1LB1RE_---1RG_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_0LC1LA_1RE0LF_1RB1LE_---1LG_1LD1LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_377_21 : ~halts (TM_from_str "1RB0RD_1LC0LC_1RA0LB_1RE0RF_1RC0LD_0RD1RG_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_377_22 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LA0LC_1LC1RD_1RF1RG_0LA1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LE_1RA0RC_1RC1LD_1LF1LG_0RA1LF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_377_23 : ~halts (TM_from_str "1RB0RE_0RC---_0LC0LD_1LE1RG_0RF1RG_1RA1RE_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_0RC0RD_1RE1LG_0LF1LG_1LA1LE_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_377_24 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0LC_1RA1LC_1RF0RE_1LG1RA_0LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.
