(* BEC7_1323.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1323) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1323_00 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD1RG_1LE0RD_0LE0LA_1RC0RC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_1LD1LG_1RE0LD_0RE0RA_1LC0LC_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1323_01 : ~halts (TM_from_str "1RB1LB_1LA0LC_1RE0LD_0LC---_1RF0RE_1LA1RG_1RE1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=001 *)
Lemma bec7_1323_02 : ~halts (TM_from_str "1RB1LB_1LC1RG_1RD0LC_1LA1LE_0RF0LE_0RB---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LG_1LD0RC_1RA1RE_0LF0RE_0LB---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G C C [1] [0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1323_03 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0RC_1RE1RC_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD0LC_1LE1LC_1RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1323_04 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0RG_1RE1RG_1LF0RE_0LF0LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD0LG_1LE1LG_1RF0LE_0RF0RB_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1323_05 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_1RF1RE_1LG1RC_1LC---_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_1LF1LE_1RG1LC_1RC---_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1323_06 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD1RB_0RE0LD_1LC1RE_0RG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD1LB_0LE0RD_1RC1LE_0LG1LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1323_07 : ~halts (TM_from_str "1RB1LC_0LA---_1LD1LE_1RE0LG_1LA0RF_0RE1RD_1LD1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1323_08 : ~halts (TM_from_str "1RB1LC_0LC1LE_---1LD_1LA0RG_1LF1LE_1RD0LE_0RD1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1323_09 : ~halts (TM_from_str "1RB1LC_0RC1RD_0LC1LA_1RE0RE_0RF1RE_0RG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LD_0RC1RA_1LE0LE_0LF1LE_0LG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1323_10 : ~halts (TM_from_str "1RB1LC_1LA0LG_0LD1LG_1LE---_1RF1LD_0RF1RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1323_11 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RB0LC_---1RE_1RF0RE_1RG0RD_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LB0RC_---1LE_1LF0LE_1LG0LD_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1323_12 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LG_0LE0RA_1RF0LE_0RF1RB_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1323_13 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LG_1LE---_1RF0LE_0RF0RB_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1323_14 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0LD_1LE1LD_1RF---_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1323_15 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0LG_0LE1LD_1RF0LE_0RF1RB_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1323_16 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1RF_0LA1LE_0LG1RA_1RB1LF_0LD---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1323_17 : ~halts (TM_from_str "1RB1LC_1RC1LB_0LD0RC_0RB1LE_0LF1RA_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1323_18 : ~halts (TM_from_str "1RB1LD_0LC1RB_0LC1RD_1LA0RE_0RF1RD_0RG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LB_0RC1LD_1RA0LE_0LF1LD_0LG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1323_19 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LC_1LA1RG_1RF0RE_0LG0RD_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1323_20 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LD0LC_0RE1LC_1RF1RG_0LD0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RD0RC_0LE1RC_1LF1LG_0RD0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=1 *)
Lemma bec7_1323_21 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RA_0LD1LE_0LF1LF_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1323_22 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_---1LC_1LB1LE_0RG1RB_0RF0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1323_23 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RC_1RE0LB_1RC1LE_---1LG_0RA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1323_24 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0RC_1LF1LE_0LB---_1LB0LG_0LG1RC") c0.
Proof. solve_bec7_vm 1000%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
