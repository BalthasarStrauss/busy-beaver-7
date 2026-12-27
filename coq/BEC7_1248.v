(* BEC7_1248.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1248) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1248_00 : ~halts (TM_from_str "1RB0LB_1RC1LA_1RD---_1LB0RE_1RF1LE_1LG0RF_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_1LD---_1RB0LE_1LF1RE_1RG0LF_0RG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_1248_01 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LD1RB_0LE0RG_1LF---_1LA1LF_0RD0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1248_02 : ~halts (TM_from_str "1RB0LC_1LA0LE_0RD0RF_1LE1RC_0LB1RA_0RD0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RE_0LD0LF_1RE1LC_0RB1LA_0LD0LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1248_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LF_1LE0RB_1RA1LA_0RA1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1248_04 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LD1LC_0RD0LE_1LF---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1248_05 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RF_1LE1RG_1RB0LE_---1RA_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LF_1RE1LG_1LB0RE_---1LA_0LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1248_06 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RF1LA_1LE---_0LB0LE_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1248_07 : ~halts (TM_from_str "1RB0LD_1LC1LA_1RE1LD_0LB---_1RF1LE_0RG0RF_1LD1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1248_08 : ~halts (TM_from_str "1RB0LD_1LC1RF_---0RA_0LE1LG_1LA1LE_1LA0RF_1LE0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1248_09 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD0RC_1RF1LE_1LA1LF_0RG---_1RC0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1248_10 : ~halts (TM_from_str "1RB0LD_1RC1LB_0RD0RC_0LE1RD_1LF1LB_0LA1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1248_11 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD1RE_1LE0RD_0LB1LE_---1LG_1RC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1248_12 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LD0RF_1RF1LE_0LD1LD_0RC1LB_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1248_13 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LF1LC_1RC1RA_---1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RF1RC_1LC1LA_---1LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1248_14 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1LD_0LE---_1LF1LC_1RG1LC_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1248_15 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LD0LF_1LG1LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1248_16 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1LB1LB_1LA0LG_0RB1RA_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1248_17 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1LG_0RE1RG_1LF0LA_1LA0LA_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1RG_0LE1LG_1RF0RA_1RA0RA_0LD1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1248_18 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0RA_1RE---_1LB0RG_0LB1LE_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD0LA_1LE---_1RB0LG_0RB1RE_1LE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1248_19 : ~halts (TM_from_str "1RB0LE_0RC1RG_0RD1RG_0RE---_1LF0RE_0LF1LG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_0LD1LG_0LE---_1RF0LE_0RF1RG_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1248_20 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LA1LD_1LE1LG_1LA1LE_0RB1RF_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1248_21 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1LD_1LE1LG_1LA1LE_0RB1RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1248_22 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LA1RD_1RC0RD_1LF0LA_0RC1LA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1RA1LD_1LC0LD_1RF0RA_0LC1RA_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1248_23 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RA_1LA0RC_0LA0LF_1RF0RG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LA_1RA0LC_0RA0RF_1LF0LG_0RB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1248_24 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0RC_0LA1LD_1RB1LB_1LE0LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
