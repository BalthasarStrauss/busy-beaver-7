(* BEC7_1852.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1852) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1852_00 : ~halts (TM_from_str "1RB0LC_1RC0RF_1RD0RA_1LE1RD_1LB0LE_1RG0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1LD0LA_1RE1LD_1RB0RE_1LG0RC_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1852_01 : ~halts (TM_from_str "1RB0LD_0LC0RB_1RA1LA_1LF0LE_1LD1LD_1RG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1852_02 : ~halts (TM_from_str "1RB0LD_0LC0RE_0LF0LD_1LA0RD_0RB0LD_1LG---_1RD0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1852_03 : ~halts (TM_from_str "1RB0LD_0LC1RC_---1LD_1LE0LA_1RF0RB_0LC1RG_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 4%nat D G F [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1852_04 : ~halts (TM_from_str "1RB0LD_0LC1RF_---1LD_1LE0LA_1RB0RG_0RF0RA_---1RC") c0.
Proof. solve_bec7_vm 1000%N 4%nat D F B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1852_05 : ~halts (TM_from_str "1RB0LD_0RC1RF_0RD1RG_1LE0RD_0LE1LF_1RB0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_0LD1LG_1RE0LD_0RE1RF_1LB0LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1852_06 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD1RG_0LE0LF_---0LF_1LB1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1852_07 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD0RC_1LG1LE_1LA1LF_0LA0RF_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1852_08 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1LF_1RA1LE_---1LA_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1852_09 : ~halts (TM_from_str "1RB0LD_1RC1LD_1LA0RE_1LB0LD_0RF0RC_1RG0LA_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D E F [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1852_10 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1LD_0LE---_1LF1LC_1LG0RC_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1852_11 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1RA1LB_1LA0LG_0RB1RA_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1852_12 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LC0LD_1LE0LE_1LA0LD_0RB0RG_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1852_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_1LE---_1LA1LF_0LA0LD_0RB0RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat E G B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1852_14 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LC_0LB0RD_1LG0LF_1LE1LC_1RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1852_15 : ~halts (TM_from_str "1RB0LE_1LC---_1RD0RC_1LA0LG_1LF1LB_0RD1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1852_16 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RD1RC_1LE---_1LA1LF_1LA1LD_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_1852_17 : ~halts (TM_from_str "1RB0LE_1LC1RB_0RD0LC_1RE1RA_1LG0RF_1RD1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_0LD0RC_1LE1LA_1RG0LF_1LD1LA_---0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1852_18 : ~halts (TM_from_str "1RB0LE_1LC1RD_---0LD_1LA0RD_0LG1LF_1RG0LB_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1852_19 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1RF_0RB1RA_1LA1LE_---1LG_1RB1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1852_20 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LD_0LF0LF_1LA1LG_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1852_21 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1RF0LG_0LG1LB_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1852_22 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_0LE1LF_1LF1LA_0LA1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1852_23 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RC_1LA0RC_1LF0LD_1LA1LG_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1852_24 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RC_1LE1RF_0LC1LA_1RD1RG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
