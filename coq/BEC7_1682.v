(* BEC7_1682.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1682) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1682_00 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LD1LA_0LE---_1RF0LE_0RF0RG_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1682_01 : ~halts (TM_from_str "1RB0LB_1LC1LB_1LF0RD_1LE1RD_---1LA_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1682_02 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LC1LD_1RD0LE_---1LF_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1682_03 : ~halts (TM_from_str "1RB0LB_1RC---_0LD1LG_0RE0LE_1RF1LF_1LC0RF_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1682_04 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD0RG_1LF1LE_1LA1LD_1RA---_0LA0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1682_05 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD---_1LA1RG_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1682_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LF_0RE1RA_1LB0RD_1LA1LG_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=011 *)
Lemma bec7_1682_07 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD0LA_1LE1LE_1RB1LC_0RG0RF_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat C F G [0] [0] [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=001 *)
Lemma bec7_1682_08 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0RA_0LF0LE_1LA1LC_0LB1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LB_1RD0LA_0RF0RE_1RA1RC_0RB1RG_0RC---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [1;0;1] [0;0;1] [0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1682_09 : ~halts (TM_from_str "1RB0LD_0LC0RC_1RD1LB_1RE1RG_---1LF_1LC0LF_0RG1RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1682_10 : ~halts (TM_from_str "1RB0LD_0LC1RF_---1LD_0LE1LG_1LA1LE_1LA0RF_1LE0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1682_11 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RD0LD_1LA1LF_0RB1RA_1LA1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1682_12 : ~halts (TM_from_str "1RB0LD_1LC1LD_1LA1RC_0LE1LD_1LF---_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1682_13 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RA0LB_1LF1LE_0RE1LA_1RG---_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1682_14 : ~halts (TM_from_str "1RB0LD_1RC0LF_1RD0LG_1RE1LG_0LB0RE_---1LC_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1682_15 : ~halts (TM_from_str "1RB0LD_1RC0RB_0LA1RB_1RE1LC_1LF0LE_0LG1LE_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B C [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1682_16 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_1LF1LC_0LA0LF_1RG1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_1RF1RC_0RA0RF_1LG1LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1682_17 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD0RC_0LG1LE_1LA1LF_0LA0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1682_18 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD1LE_1LE0RD_0LB1LE_---1LG_1RC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1682_19 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LA1LC_0LG1RF_1RB---_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RA1RC_0RG1LF_1LB---_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1682_20 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD1RF_1LA0RG_0LA1LD_1RB---_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD1LF_1RA0LG_0RA1RD_1LB---_1LD1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1682_21 : ~halts (TM_from_str "1RB0LE_0LC0RF_0LA1LD_1RE1LC_1LA1LE_0RG1RA_---0RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F G [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1682_22 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE1RD_0RE---_1LA1LG_0RB1RA_1LA1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1682_23 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0RA_1RE0LG_1LB0RD_0LB1LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD0LA_1LE0RG_1RB0LD_0RB1RE_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=100 *)
Lemma bec7_1682_24 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RG_1LA0LD_1LD0RA_1RE1RA_1LF---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [1;1;0] [1;0;0] [1;1;0] [1] 5000%N. Qed.
