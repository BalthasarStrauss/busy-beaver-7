(* BEC7_326.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 326) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_326_00 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LB_1RA1LC_1RF0RB_0RG0LF_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=001 *)
Lemma bec7_326_01 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LB_1RA1LF_0RB0LB_0LE1LG_1LF---") c0.
Proof. solve_bec7_vm 1000%N 2%nat F A A (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_326_02 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD0LD_1RA1LC_0LG1LF_1RE0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_326_03 : ~halts (TM_from_str "1RB0RA_1RC0RG_0LD0LE_1LF0LE_1RG1LC_1RA1LD_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_326_04 : ~halts (TM_from_str "1RB0RA_1RC0RG_1RD1LE_0LC0RA_1LC0LF_1RD0LD_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_326_05 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RG_1RA1LE_1LD0LF_0RG0LC_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_326_06 : ~halts (TM_from_str "1RB0RB_0LC0RE_1RA1LD_1LC0LF_1LB0RB_1LD1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_326_07 : ~halts (TM_from_str "1RB0RB_0RC1RD_1LD---_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LD_1RD---_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_326_08 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LD1LC_1RA1LE_0RF0LA_1LG0LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_326_09 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF1LG_---1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF1RG_---1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_326_10 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RE1LA_---0LB_1RF1LE_0LG0RF_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_326_11 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RD1RC_1LE0RD_0LE0LF_1RA1LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1LD1LC_1RE0LD_0RE0RF_1LA1RF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_326_12 : ~halts (TM_from_str "1RB0RC_1RC---_0RD0LG_1LE0RD_0LE0LF_1RA1RC_1RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_0LD0RG_1RE0LD_0RE0RF_1LA1LC_1LF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_326_13 : ~halts (TM_from_str "1RB0RC_1RC1LF_0LD0RA_0LF1LE_---1LC_1LB0LG_0RG0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_326_14 : ~halts (TM_from_str "1RB0RC_1RC1LF_1LD1RB_0LE0LD_1RE0RB_0RG---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RF_1RD1LB_0RE0RD_1LE0LB_0LG---_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_326_15 : ~halts (TM_from_str "1RB0RD_0LC0LF_1LD1LB_0LE0LB_0LF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_326_16 : ~halts (TM_from_str "1RB0RD_0LC0RB_1RA1LC_1LE1LE_1LF1LG_1LA0LD_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_326_17 : ~halts (TM_from_str "1RB0RD_0RC---_1LC1RD_1LF1RE_1LB0RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1RC1LD_1RF1LE_1RB0LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_326_18 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD1RF_1LE0RE_1RB0LE_1RA1RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LG_1RD1LF_1RE0LE_1LB0RE_1LA1LA_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_326_19 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RG_1LE0RE_1LF0LE_0RB1RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LG_1RE0LE_1RF0RE_0LB1LB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_326_20 : ~halts (TM_from_str "1RB0RD_0RC1RG_1LD1RF_1LE0RE_1RB0LE_0LF1RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LG_1RD1LF_1RE0LE_1LB0RE_0RF1LA_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_326_21 : ~halts (TM_from_str "1RB0RD_1LC0LB_0RC1RA_1LE0RF_1LB1RE_---1RG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_0LC1LA_1RE0LF_1RB1LE_---1LG_1LD0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_326_22 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA1LB_1RC0RA_0RG0LF_1RB0LB_1RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_326_23 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE0LG_1LF0RF_1RB0LD_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_326_24 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE1LF_0RD0RG_1LG---_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
