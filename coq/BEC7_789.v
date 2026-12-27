(* BEC7_789.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 789) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_789_00 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LA---_0RG0RE_0LF0LE_1RD1LE_1RA0RD") c0.
Proof. solve_bec7_vm 1000%N 4%nat E G D [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_789_01 : ~halts (TM_from_str "1RB1LB_0LC0LB_1LE1RD_0LA1RG_1LF---_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_789_02 : ~halts (TM_from_str "1RB1LB_1LC0LC_0LD1LC_1LE---_1RF1LE_0RG0RF_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_789_03 : ~halts (TM_from_str "1RB1LB_1LC1LE_1RE0LD_1LC1LG_1LA0RF_0RE1RC_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_789_04 : ~halts (TM_from_str "1RB1LB_1LC1RE_---0LD_1LA0LF_1RB0RE_1LG0LG_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_789_05 : ~halts (TM_from_str "1RB1LC_0LC0RG_1LA1RD_1LE---_1RF0LE_0RF0RB_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_789_06 : ~halts (TM_from_str "1RB1LC_0LC1LB_0LA1RD_1LE---_1RF1LE_1RG0RF_0LB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_789_07 : ~halts (TM_from_str "1RB1LC_0RC0RG_1RD0RC_1LE1RC_1LF0LE_0RG1LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1LD0LC_1RE1LC_1RF0RE_0LG1RE_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_789_08 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LA0LG_1RE0LD_0RE0RF_0LA0RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_789_09 : ~halts (TM_from_str "1RB1LC_1LC---_1LF0RD_0RC1RE_1RC0LG_0LA1LA_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_789_10 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LA0LD_1LB1LG_1RE0RF_0LA0RE_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_789_11 : ~halts (TM_from_str "1RB1LC_1LC1RB_0RD0LC_0LB1RE_1LA0RF_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LB_0LD0RC_0RB1LE_1RA0LF_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_789_12 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LA1RD_1RC1RE_---1RF_1LF0LG_0LD1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_789_13 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0RB_0LA0LE_0LD1LF_0RG---_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD0LB_0RA0RE_0RD1RF_0LG---_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_789_14 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RE1RD_1LA0RC_1RF---_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LB_1LE1LD_1RA0LC_1LF---_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_789_15 : ~halts (TM_from_str "1RB1LD_0LC1RE_1LF0LD_0LE0LC_0RB0RE_1LA1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F E B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_789_16 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_---1LC_1LB0LF_0RG1RB_1LE0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_789_17 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_0RG1LC_1LB1LE_0RC0LD_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_789_18 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1RE_1LA0LA_0LG1LF_0LB0LE_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_789_19 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD0LF_1LA1LE_---1LF_1RG0LF_0RG0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_789_20 : ~halts (TM_from_str "1RB1LD_1RC1LA_1RD---_1LE0LD_1RF1RB_0RG0RF_0LE1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_789_21 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LF0LG_1LB0RE_1LC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_789_22 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_---1RD_0RB1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_789_23 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RC0LE_1LA0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_789_24 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RC0RE_0LF1LE_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
