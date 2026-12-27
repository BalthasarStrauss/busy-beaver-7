(* BEC7_412.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 412) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_412_00 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_0LE1LG_1LF1LA_0LA0LD_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_412_01 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0RC_0RF0RA_1LF1LA_0LG0LA_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_412_02 : ~halts (TM_from_str "1RB0LE_1RC1LG_0LD0RC_0RB1LA_0LF1LG_0LC---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_412_03 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD---_1LA1LD_0LF1LA_1RG0LE_0RG1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_412_04 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_0LE1LB_1LB---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_412_05 : ~halts (TM_from_str "1RB0LF_0RC0LG_1RD---_1RE0RG_1LF0RA_0RE1LB_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_1LD---_1LE0LG_1RF0LA_0LE1RB_0RB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B G [1] [0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_412_06 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RB_1LE0RG_---1LA_1RC0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_412_07 : ~halts (TM_from_str "1RB0LF_0RC1RC_0LD0RB_1LE0RC_1LA0LB_1LC0LG_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_412_08 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RG_1RE1LG_0LA---_0LA1LF_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LG_1LE1RG_0RA---_0RA1RF_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_412_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RF0LD_1LA1LG_0RB1RA_1LA1LD_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_412_10 : ~halts (TM_from_str "1RB0LF_1LC1LD_0LD1LA_1LE1LD_1RF0LC_---1RG_1LE0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=011 *)
Lemma bec7_412_11 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RD_1RE0RG_1LF1LE_0LA0LE_0RC0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;1;1] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_412_12 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1RB_0RE0LC_1LF1RD_0LA1LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD1LB_0LE0RC_1RF1LD_0RA1RF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_412_13 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_0RB0LA_---1LG_1LD0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_412_14 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LA_1LB1LG_---0RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_412_15 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD0RC_0LE1RG_1LA---_0LD1LE_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_412_16 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD0RG_1LE0RB_---0RF_1LA1LF_0LD0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_412_17 : ~halts (TM_from_str "1RB0LG_0LC---_1LD0LC_0RE0RA_1RG1RF_0RE0RD_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1RD0RC_0LE0LA_1LG1LF_0LE0LD_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_412_18 : ~halts (TM_from_str "1RB0LG_0LC0RD_1RA0LD_0RB1LE_1LF---_1LB1RA_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D B [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_412_19 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RA1LD_1LE1LB_1RC---_0RB0LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_412_20 : ~halts (TM_from_str "1RB0LG_0LC1LE_1RD1LC_0RE0RD_0LF1LC_1LE0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_412_21 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RD1LC_1RE0RD_0LE1LF_0LA0RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_412_22 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LE1LD_1LC0LA_0RB1RA_1RB0RF_---1RB") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_412_23 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0LC_1RE1LC_1RF0RE_1LA1RE_1LG1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_412_24 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF1LD_0RB1LB_0RC1RA_---1RB_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
