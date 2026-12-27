(* BEC7_1886.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1886) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1886_00 : ~halts (TM_from_str "1RB1LA_1RC1RD_1RD0RG_1RE0RC_1LF0RE_0LF0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_1LD0LG_1LE0LC_1RF0LE_0RF0RG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1886_01 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RC_0LD0LA_1RF0RG_---0LE_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD0LC_0RD0RA_1LF0LG_---0RE_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1886_02 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD0RG_0RE---_0RF0RC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_1LD0LG_0LE---_0LF0LC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1886_03 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0RG_1LE1RD_0LA0LE_0RE0RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD0LG_1RE1LD_0RA0RE_0LE0LC_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1886_04 : ~halts (TM_from_str "1RB1LA_1RC1RG_0LC1RD_1RE1RD_1LF0RE_0LF0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_0RC1LD_1LE1LD_1RF0LE_0RF0RA_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=11 *)
Lemma bec7_1886_05 : ~halts (TM_from_str "1RB1LB_0LC---_1RE0LD_1LC1LD_0LD1RF_0LG0RF_0RD1LA") c0.
Proof. solve_bec7_vm 1000%N 0%nat D F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1886_06 : ~halts (TM_from_str "1RB1LB_1LC0LA_1LD0LD_1RE1LG_1RF1LE_0LD0RF_---0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1886_07 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LD1RC_1LE0LD_0RF1RC_1RA1RE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_1RD1LC_1RE0RD_0LF1LC_1LA1LE_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1886_08 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1RG_0RE1RC_1LF1RE_0LB0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD1LG_0LE1LC_1RF1LE_0RB0RF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_1886_09 : ~halts (TM_from_str "1RB1LB_1RC1LG_1LD---_1LG1RE_1RD1RF_0RE0RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RG_1RD---_1RG1LE_1LD1LF_0LE0LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E G A [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1886_10 : ~halts (TM_from_str "1RB1LB_1RC1RD_0LA0LF_1RE1LD_0RB0RE_---1LG_0LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=011 *)
Lemma bec7_1886_11 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_0LE1LA_1RF0LG_1RG0RF_0RC0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat C F F (@nil Sym) (@nil Sym) [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1886_12 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RG_1RE1LA_1LF1LE_1RC0LE_0RC1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1886_13 : ~halts (TM_from_str "1RB1LC_0LA1RG_0LD0LC_1LE1RB_1LF---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1886_14 : ~halts (TM_from_str "1RB1LC_0LC---_1LE0RD_0RC1RG_1LF1LA_1LG1LF_1RC0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1886_15 : ~halts (TM_from_str "1RB1LC_0LC1LE_1LD1RC_0RB0LD_1RF0RF_1LA0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RE_1RD1LC_0LB0RD_1LF0LF_1RA0LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1886_16 : ~halts (TM_from_str "1RB1LC_0LC1RA_---0RD_1LE1RD_1LF0LE_1RF1RG_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LA_---0LD_1RE1LD_1RF0RE_1LF1LG_0LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=10 *)
Lemma bec7_1886_17 : ~halts (TM_from_str "1RB1LC_0LC1RD_1RE1LA_1RA0RD_1LG1LF_1LE0LF_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E D A [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1886_18 : ~halts (TM_from_str "1RB1LC_1LA1LD_0LB0LG_1RE0LD_0RE0RF_1RB1RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1886_19 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LD_0LE1LD_0LF---_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1886_20 : ~halts (TM_from_str "1RB1LC_1LC0LE_---1LD_1LA0RE_0RD1RF_1RD0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1886_21 : ~halts (TM_from_str "1RB1LC_1LC0RB_0LD1LA_1RA1LE_---1LF_1LC0LG_0RF0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1886_22 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LC_1RE0RD_1RF1RB_1RG1LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat C D B [0;1] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1886_23 : ~halts (TM_from_str "1RB1LC_1RC0RA_1LD1RC_0RE0LD_0LC1RF_0RB1RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LA_1RD1LC_0LE0RD_0RC1LF_0LB1LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1886_24 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0RC_1LF1LE_0LB---_1LB0LG_0LA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
