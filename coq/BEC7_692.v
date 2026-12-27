(* BEC7_692.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 692) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_692_00 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RE_0RE1RD_1LF1RE_0LA0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_0LD0LE_0LE1LD_1RF1LE_0RA0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_692_01 : ~halts (TM_from_str "1RB1LB_1LC0RD_0RG1LA_0RB1RE_1RB0LF_1LE1LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_692_02 : ~halts (TM_from_str "1RB1LB_1LC0RF_0LC0LD_1LE0LG_1RF---_0RB1RF_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_0RC0RD_1RE0RG_1LF---_0LB1LF_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_692_03 : ~halts (TM_from_str "1RB1LB_1RC0LC_1RD1LF_0LE0RD_0LA1LA_1LC0LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_692_04 : ~halts (TM_from_str "1RB1LB_1RC1RF_0RD0LB_1RE1RD_1LA---_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LF_0LD0RB_1LE1LD_1RA---_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_692_05 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0RE_1LF1RE_0RC0LF_1LG1RF_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LD0LE_1RF1LE_0LC0RF_1RG1LF_0LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_692_06 : ~halts (TM_from_str "1RB1LC_0LA1RG_0LD0LC_1LE0RB_1LF---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_692_07 : ~halts (TM_from_str "1RB1LC_0LB1LA_1RD1LF_0RE1RD_1RF---_1LB0RG_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB1RA_1LD1RF_0LE1LD_1LF---_1RB0LG_0LF0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_692_08 : ~halts (TM_from_str "1RB1LC_0RC0RB_0LD1LG_1LE---_1RA0LF_0RB1LD_0LE1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_692_09 : ~halts (TM_from_str "1RB1LC_0RC1LE_0LD0RE_1LA0LC_1RF0LE_0RF0RG_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_692_10 : ~halts (TM_from_str "1RB1LC_0RC1RA_0LD0RB_1LE---_0RE1LF_0LA0LG_0LF0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat C C B [1] [0] [0;0;0;1] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_692_11 : ~halts (TM_from_str "1RB1LC_1LA---_1LD1LG_1RE0LC_0RG0RF_0RE1RD_0RA0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=01 *)
Lemma bec7_692_12 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA1RF_0LE0RB_1LF1RD_0LG0LA_1LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D D [1;0] [0;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_692_13 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LE_0RB---_1LF1LE_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_692_14 : ~halts (TM_from_str "1RB1LC_1LA1RB_0RD0RE_---1LB_1RF1RC_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_0LD0LE_---1RB_1LF1LC_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_692_15 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD1LF_1LE---_0LF1LE_1RG0LE_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_692_16 : ~halts (TM_from_str "1RB1LC_1LC1RD_---1LD_1LA0RE_0RD1RF_1RD0LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_692_17 : ~halts (TM_from_str "1RB1LC_1RC0RB_0LD1LF_0LG1RE_0LA---_1RB1LF_0RE1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_692_18 : ~halts (TM_from_str "1RB1LC_1RC1RA_1RD0LA_1RE1LF_1LB---_1RG0LF_0RG1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_692_19 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA0LE_0LG0RF_0RE1LB_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_692_20 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LD0LC_0RE1RB_1RF0RG_0RA0RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RD0RC_0LE1LB_1LF0LG_0LA0LB_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_692_21 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LD0LC_0RE0RG_0LC1RF_0RA0RD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1RD0RC_0LE0LG_0RC1LF_0LA0LD_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_692_22 : ~halts (TM_from_str "1RB1LD_1LC1RG_---0RD_0LB0LE_1LF0LD_1LA0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F G B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_692_23 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RC_1LE0LD_1RF0RA_1RD0RG_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_1RD1LC_1RE0RD_1LF0LA_1LD0LG_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_692_24 : ~halts (TM_from_str "1RB1LD_1RC---_1RD1RG_1LE0RC_0LA0LF_0LE1LD_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_1LD1LG_1RE0LC_0RA0RF_0RE1RD_0LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
