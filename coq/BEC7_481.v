(* BEC7_481.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 481) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_481_00 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RE0LD_1LB0LC_---0RA_1RB1LG_0RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LF_1LE0RD_1RB0RC_---0LA_1LB1RG_0LG0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_481_01 : ~halts (TM_from_str "1RB1RC_1LC1RG_0RA1LD_1RA0RE_1LF1RE_0LC0LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_0LA1RD_1LA0LE_1RF1LE_0RC0RF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_481_02 : ~halts (TM_from_str "1RB1RD_0RC0RD_0RD---_1LE0RA_1LF1RE_0RG0LF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LD_0LD---_1RE0LA_1RF1LE_0LG0RF_0RC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_481_03 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD0LE_1LE1RD_1LA0LE_1RG---_0RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LF_1RD0RE_1RE1LD_1RA0RE_1LG---_0LB0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_481_04 : ~halts (TM_from_str "1RB1RD_0RC1LE_1RD1LC_0LB0RD_1RA0LF_1LC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_481_05 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LA0RD_0RE1RD_1RF---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RB_1RA0LD_0LE1LD_1LF---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_481_06 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LA0RC_1LE0LB_0LF0LD_1LB0RG_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_481_07 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RD_---1RG_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LD_---1LG_0RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_481_08 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RG_0LA1RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LG_0RA1LF_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_481_09 : ~halts (TM_from_str "1RB1RE_0RC---_0LD0RG_0LA0LC_1RF0RE_1LD1LA_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_0RD0LG_0RA0RC_1LF0LE_1RD1RA_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_481_10 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RC_0LA1LE_1LF0RG_0LF1LD_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD1LC_0RA1RE_1RF0LG_0RF1RD_0LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_481_11 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD0RG_0RA1LE_1LF1RE_0LD0LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LB_1RD0LG_0LA1RE_1RF1LE_0RD0RF_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_481_12 : ~halts (TM_from_str "1RB1RE_1LC---_1LD0LC_1RA0RG_0RF0RB_0LE1RF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RD0RC_1LA0LG_0LF0LB_0RE1LF_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_481_13 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC1LD_0RA1LA_0RF1LD_0RG---_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC1RD_0LA1RA_0LF1RD_0LG---_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_481_14 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_0LC1LB_1RG1RF_0RA---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1LA0RD_0RC1RB_1LG1LF_0LA---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_481_15 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1LE0RC_0RA0RF_0RA0RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1RE0LC_0LA0LF_0LA0LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_481_16 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0LG_0RF---_1RD1RG_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0RG_0LF---_1LD1LG_0LF1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_481_17 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RF_0RD1RG_0RD0LB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LF_0LD1LG_0LD0RB_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_481_18 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA1RF_0RB---_0LG0LD_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA1LF_0LB---_0RG0RD_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_481_19 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD0RF_0LD0LA_1LD0RE_1LA1RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LG_1RD0LF_0RD0RA_1RD0LE_1RA1LF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_481_20 : ~halts (TM_from_str "1RB1RE_1RC1RF_0LD---_0LD1LA_1LD0RE_0RG1LF_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_0RD---_0RD1RA_1RD0LE_0LG1RF_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_481_21 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD---_0LD1LA_1LD0RE_0RG1RA_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD---_0RD1RA_1RD0LE_0LG1LA_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_481_22 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LC0RD_1LA1RD_1LF0RE_0LF0LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_1RC0LD_1RA1LD_1RF0LE_0RF0RA_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_481_23 : ~halts (TM_from_str "1RB1RF_0LC---_1LF0LD_1RA1LE_0LC0LE_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_481_24 : ~halts (TM_from_str "1RB1RF_0LC0RG_1RA0RD_1LE1RD_1LC0LE_0RB1RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LG_1LA0LD_1RE1LD_1RC0RE_0LB1LA_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
