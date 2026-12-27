(* BEC7_931.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 931) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_931_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1RG_1LE1LD_1LA0LC_0RB1RA_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_931_01 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD1LD_1LE1LF_1LA1LC_1LA---_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_931_02 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RB_1LA1RB_1LB0LF_1LE0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LB_1RA1LB_1RB0RF_1RE0RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_931_03 : ~halts (TM_from_str "1RB0LE_1RC1LE_1LD0LF_1LA1LE_---1LB_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_931_04 : ~halts (TM_from_str "1RB0LE_1RC1LG_0LD0RC_1RB1LA_0LF1RG_1RD---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_931_05 : ~halts (TM_from_str "1RB0LF_0LC---_0RD0RC_1LE1RD_1RF1LA_0LG1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_931_06 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF1LD_0LE1LE_1LC---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_931_07 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LD1LC_1RB1LG_0LF0RE_0RA0LD_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C E B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_931_08 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1RC_1LE0RC_0RC1LF_1LA0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD1LC_1RE0LC_0LC1RF_1RA0RA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_931_09 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD1LC_0LB0RD_0LA---_1LG1LC_1LB1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_931_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LG1LD_1RE1LB_0RB1RA_1LA1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_931_11 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1RG_1LE0RD_0LE0LF_1RA1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD1LG_1RE0LD_0RE0RF_1LA1RA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_931_12 : ~halts (TM_from_str "1RB0LF_1RC0RE_0LD0RC_0RE1LE_0LA1LE_1LC1LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_931_13 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LF1LE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_931_14 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_1LE1RB_1RF1LE_1LA0LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_931_15 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA1LD_0LE1LB_0RB1LF_0RA---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_931_16 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LA1RD_1LE---_0LC1LE_0RB1RA_1LB1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_931_17 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LG0LD_1LE1LB_0RF---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_931_18 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1LE1LA_1RF---_1LB0RF_1LF0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_931_19 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1RE1LA_1RF0LB_1LB0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_931_20 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0LE_1LC1LG_1RF1LE_0RB0RD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_931_21 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA1RF_---1LE_0LA1LB_1RC0RF_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA1LF_---1RE_0RA1RB_1LC0LF_1RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_931_22 : ~halts (TM_from_str "1RB0LG_0RC1RC_0LD0RF_1LE---_1LA0LF_0RC0RC_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_931_23 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA0RF_1RE1RG_1LF---_1RC1RF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_1RA0LF_1LE1LG_1RF---_1LC1LF_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_931_24 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RB1LD_1RE0LC_1LA0RE_---1RD_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.
