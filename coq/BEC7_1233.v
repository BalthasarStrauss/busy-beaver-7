(* BEC7_1233.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1233) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1233_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LD1LC_1RA0LE_0RG1RA_1LA1LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=1 *)
Lemma bec7_1233_01 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LB_1RD0LG_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat B C D [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1233_02 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD1LA_1RE1LD_0LC0RE_1LG0LB_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1233_03 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD1LG_1RE1RA_1LA0RB_0LA1LE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD1RG_1LE1LA_1RA0LB_0RA1RE_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1233_04 : ~halts (TM_from_str "1RB0LG_0LC0LD_1LE1LD_0LB1RA_1RF1LE_0RA0RF_---0RE") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1233_05 : ~halts (TM_from_str "1RB0LG_0RC0RB_0LD1LF_1LE---_0LA1LD_1RB1LF_0LC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1233_06 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0LF_0LE0LA_1RC1LE_1RB1LF_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1233_07 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD1LC_0LB0RD_1RF---_1LG1LA_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1233_08 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA0LD_0RE1RE_0RF---_1RC1RF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_1RA0RD_0LE1LE_0LF---_1LC1LF_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1233_09 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RF0RB_1RE1LA_1LF---_1LG1RC_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1LF0LB_1LE1RA_1RF---_1RG1LC_0RC0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1233_10 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LA1LD_1LE1LD_1RF---_0RB1RF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1233_11 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LD1LC_1RE---_1RF0LE_0RF1LA_0RC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1233_12 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LD1LB_1RE0LD_0RE1RB_---1LA_1LC0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1233_13 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LA0LF_1LE---_0LB1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1233_14 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1LF_1RD1LC_0LA---_0LF1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1233_15 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1RC_1LA0LD_0RF1LD_1RA0RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1LC_1RA0RD_0LF1RD_1LA0LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1233_16 : ~halts (TM_from_str "1RB0LG_1RC1RE_1RD1LA_1LE0RD_0LF1LE_1RC1LC_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1233_17 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD0LE_1RE1RC_1RG0LF_---1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1233_18 : ~halts (TM_from_str "1RB0RA_0LC0LD_1LF1LD_0LE0RG_1LC0LD_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1233_19 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE0LG_1LF0LG_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1233_20 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LG1LD_0LE---_1RF1RG_1RA1LG_1LF0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1233_21 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RD0LD_1RA0LE_0RF1LF_1RG1LA_1LC---") c0.
Proof. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1233_22 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RB1LD_0LE0LF_0LF---_1RC0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1233_23 : ~halts (TM_from_str "1RB0RA_0LC1RA_---0LD_1LE1RG_1RF0LC_1RA1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1233_24 : ~halts (TM_from_str "1RB0RA_0RC---_1RD0LG_1LE0LE_1RC0LF_0LD0RF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
