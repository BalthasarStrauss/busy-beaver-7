(* BEC7_1635.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1635) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1635_00 : ~halts (TM_from_str "1RB1LC_1LC1RB_1LD0LC_0RE1RA_1RG1RF_0RG---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LB_1RD0RC_0LE1LA_1LG1LF_0LG---_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1635_01 : ~halts (TM_from_str "1RB1LC_1RC0RB_1RD1LE_0LA1LD_0LG1RF_1RB1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1635_02 : ~halts (TM_from_str "1RB1LC_1RC1RD_0RD0RE_1LA0RG_1LF1RE_0LA0LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LD_0LD0LE_1RA0LG_1RF1LE_0RA0RF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1635_03 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LD0RE_---1LA_1LE1RF_1LG1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_1RD0LE_---1RA_1RE1LF_1RG1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1635_04 : ~halts (TM_from_str "1RB1LD_0LC1RB_0RE1RD_1LA0RC_0RF---_1LG0RF_0LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LB_0LE1LD_1RA0LC_0LF---_1RG0LF_0RG1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=01 *)
Lemma bec7_1635_05 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_---0RF_0LB1RG_0LC0RE") c0.
Proof. solve_bec7_vm 1000%N 0%nat D B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1635_06 : ~halts (TM_from_str "1RB1LD_0RC1RB_0LD---_1LA0RE_0RF1RD_1LG0RF_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_0RD---_1RA0LE_0LF1LD_1RG0LF_0RG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1635_07 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RA_0LD0LE_1LF0LC_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1635_08 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LA0RC_0RE0LB_---1LF_1LG0LE_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1635_09 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RG_---1LC_1LB1LF_1LB0RC_1RE1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1635_10 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RG_0RC1LC_1LB1LF_1LB---_0RA1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1635_11 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA0RE_1LF1LC_0RC0RF_1LA---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1635_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD0LF_1LA0LE_1LF1LC_0LD0RG_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1635_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1RC_1LA1RE_1LG0LF_1LD1LE_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1635_14 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LD_1LC0LE_0LC---_1RD0RG_1RF0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat D G G (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1635_15 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LA0LE_1RC0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1635_16 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1LB0LF_1RC1LE_1RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1635_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1RB0LF_0RG1LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1635_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0RD0RC_1RE0LF_0LA1RD_---0LG_0LB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1635_19 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_0LE0RA_1LB1RF_1LB0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1635_20 : ~halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_1RA0LF_0LD1LE_0LG1LE_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1635_21 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RA1LD_0LE0LF_1LA0LG_0RD1RE_---1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1635_22 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_0LC0LF_1RE0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_1635_23 : ~halts (TM_from_str "1RB1LE_0LC1RG_1LD0LB_1LE---_0LF0LE_1LA1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G B [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1635_24 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LC_0LA0RD_1LF0RG_1RC0LG_0LF0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.
