(* BEC7_1466.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1466) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1466_00 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA1RC_1LE---_1RE1LC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA1LC_1RE---_1LE1RC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1466_01 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_1LE0LA_0RD0LE_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LA_1RE0RA_0LD0RE_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1466_02 : ~halts (TM_from_str "1RB1RF_0RC1RC_0RD---_1LE1RG_0LE1LA_1LE0RF_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LC_0LD---_1RE1LG_0RE1RA_1RE0LF_0LC1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1466_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RA1RD_1LE0RD_0LE0LC_---1RG_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LA1LD_1RE0LD_0RE0RC_---1LG_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1466_04 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RE1LD_0LE0LD_1LB1LA_1RG1RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LF_0LE1RD_0RE0RD_1RB1RA_1LG1LA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1466_05 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LE0RD_0RB1RD_0LA0LE_1LD0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1RE0LD_0LB1LD_0RA0RE_1RD0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1466_06 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_1LE0RG_0RA0RD_0RA0RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_1RE0LG_0LA0LD_0LA0LE_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1466_07 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_1RE0RF_1LB1LA_0RG0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_1LE0LF_1RB1RA_0LG0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1466_08 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RE0LD_1LB0LD_---0RA_1RE0RE_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LG_1LE0RD_1RB0RD_---0LA_1LE0LE_1LB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1466_09 : ~halts (TM_from_str "1RB1RF_1RC---_0LC1LD_1RA1RE_1LC0RE_0RG1LG_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0RC1RD_1LA1LE_1RC0LE_0LG1RG_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1466_10 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0RE_0LD1RE_1LA1RD_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1LD0LE_0RD1LE_1RA1LD_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1466_11 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD0LC_0RB1RE_---0RF_1LG0RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD0RC_0LB1LE_---0LF_1RG0LA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1466_12 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1RA_1LE1RD_0RF0LE_0LD1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1LA_1RE1LD_0LF0RE_0RD1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1466_13 : ~halts (TM_from_str "1RB1RF_1RC0RC_0LD0RD_1RA1LE_1RC0LE_0RG---_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LC_0RD0LD_1LA1RE_1LC0RE_0LG---_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1466_14 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0LE_0RE0LD_1LC1RA_0RG---_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD0RE_0LE0RD_1RC1LA_0LG---_0RE0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1466_15 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0LE_0RE0LD_1LC1RA_0RG---_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD0RE_0LE0RD_1RC1LA_0LG---_0LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1466_16 : ~halts (TM_from_str "1RB1RF_1RC0RF_0LC1LD_0RD0LE_1LF---_0RA1RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LF_0RC1RD_0LD0RE_1RF---_0LA1LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1466_17 : ~halts (TM_from_str "1RB1RF_1RC1LB_0RD0RE_0LE---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RB_0LD0LE_0RE---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1466_18 : ~halts (TM_from_str "1RB1RF_1RC1LF_1RD0RC_0LD1LE_0LA1RC_1LB0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1466_19 : ~halts (TM_from_str "1RB1RF_1RC1LG_1LD---_1RF1LE_1LD0LE_1RA0RF_0RG0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1466_20 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD---_1LF1LE_1LD0LE_0RG0RA_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD---_1RF1RE_1RD0RE_0LG0LA_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1466_21 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RD_1RE1RD_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LD_1RB0LD_1LE1LD_1RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1466_22 : ~halts (TM_from_str "1RB1RF_1RC1RE_0LC0RD_1LA1RD_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LE_0RC0LD_1RA1LD_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1466_23 : ~halts (TM_from_str "1RB1RG_0LB1LC_1LD1RF_1LE1RD_0RC0LE_---0RG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1RC_1RD1LF_1RE1LD_0LC0RE_---0LG_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1466_24 : ~halts (TM_from_str "1RB1RG_0LC1LD_1LD1LB_0LE1LC_1RF1LE_0RG0RF_---0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
