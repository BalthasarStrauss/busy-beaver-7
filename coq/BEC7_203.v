(* BEC7_203.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 203) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_203_00 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA1RB_1LF0RG_1LC1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA1LB_1RF0LG_1RC1LD_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_203_01 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_0LE1RF_1RB0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_0RE1LF_1LB0LD_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_203_02 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LD1LA_0RE1LG_1RF0LC_---1RA_0RA0LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_203_03 : ~halts (TM_from_str "1RB0LA_1RC0LF_0RD1RC_1LE1RE_1LA0RF_0RE1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0RF_0LD1LC_1RE1LE_1RA0LF_0LE1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_203_04 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LF1LD_1RE1LD_0RC0RE_0LG1LD_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_203_05 : ~halts (TM_from_str "1RB0LB_1LC1LE_---1LD_0LE0LA_1RF1LG_1RA0RF_1LE1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_203_06 : ~halts (TM_from_str "1RB0LB_1RC0RC_1LD1RC_0RE0LD_1RF1RG_0LA0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LC_1RD1LC_0LE0RD_1LF1LG_0RA0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_203_07 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD0RC_0LD1LA_0LB0RF_1RG1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LE_1RD0LC_0RD1RA_0RB0LF_1LG1LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_203_08 : ~halts (TM_from_str "1RB0LC_0LA0RA_0RD0LG_1RE0LD_1RF---_0RB0RF_0LD1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_203_09 : ~halts (TM_from_str "1RB0LC_0LC1RE_0LA1LD_1LA0RF_1LE1RA_1RD1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LE_0RA1RD_1RA0LF_1RE1LA_1LD1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_203_10 : ~halts (TM_from_str "1RB0LC_0RC---_0RD1RD_1LE0RD_0LA1RF_1LB1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_203_11 : ~halts (TM_from_str "1RB0LC_1LA0LE_0RD1LC_0RB0LG_1RF1LE_1RA0RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_203_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_0RD0LC_0LE0RB_1LC1RE_1RE0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0LD0RC_0RE0LB_1RC1LE_1LE0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_203_13 : ~halts (TM_from_str "1RB0LC_1RC---_1RD1RA_1RE1RD_1LF0RD_0RA0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_1LD1LA_1LE1LD_1RF0LD_0LA0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_203_14 : ~halts (TM_from_str "1RB0LC_1RC0RB_0LD1LC_1RA1LE_1LF1RC_0LG---_0LE1LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_203_15 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0RA_1LE1RD_1LF0LE_1RF0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD0LA_1RE1LD_1RF0RE_1LF0LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_203_16 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LA---_1RE1LD_1LC1LF_1RG0LF_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_203_17 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LE1LD_1LA1LF_0RB1RA_1LA1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_203_18 : ~halts (TM_from_str "1RB0LD_1LC1RC_0RF1LD_0LE0LD_1RE0RA_---1RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LC_0LF1RD_0RE0RD_1LE0LA_---1LG_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_203_19 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD0LC_1RE1LA_0RA1RE_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD0RC_1LE1RA_0LA1LE_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_203_20 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RD_0RC1LE_1LA0LF_1LB0LG_1LB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_203_21 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD0RC_0RA1LE_0RG0LF_0LG---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_203_22 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RE_0LA1LD_0RF0RC_0RG---_0LD0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_203_23 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RB_0LA1RE_0LE1LC_1RC1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LB_0RA1LE_0RE1RC_1LC1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_203_24 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1LB0RA_1LA0LG_0RB1RA_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
