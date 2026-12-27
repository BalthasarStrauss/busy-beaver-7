(* BEC7_095.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 95) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_095_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1LG_1LE0LC_1LA1LC_0RB1RA_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_095_01 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RF_1LA0RC_0LA1LD_0LF1RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1LF_1RA0LC_0RA1RD_0RF1LC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_095_02 : ~halts (TM_from_str "1RB0LF_0LC---_0LC0LD_1RE1RG_0RF1RA_1LD1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0RC0RD_1LE1LG_0LF1LA_1RD1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_095_03 : ~halts (TM_from_str "1RB0LF_0LC0LF_1LD1LB_0LE0LB_1LF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_095_04 : ~halts (TM_from_str "1RB0LF_1LC0LA_0RG0RD_0RC1LE_0LF---_1RD1LE_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_095_05 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RE0LD_0LC1LB_1RF0RA_0RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LE0RD_0RC1RB_1LF0LA_0LG---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_095_06 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD1LD_1RE0RC_0LA1LB_1LD1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C D [0] [0] [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_095_07 : ~halts (TM_from_str "1RB0LF_1RC0LG_0RD0RC_1LE1RD_1LD1LA_---0LB_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_095_08 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD---_1RE1RG_1LA0RD_0LA1LE_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LD_1LD---_1LE1LG_1RA0LD_0RA1RE_1LE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_095_09 : ~halts (TM_from_str "1RB0LF_1RC1LA_1RD1LC_0LE0RD_0RC1LA_1LC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_095_10 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1LF1RE_1LA---_0RA1LG_1LA0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_095_11 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_0LA0RD_1LG1LA_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_095_12 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_1LE1LB_0LF---_1LG0LC_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_095_13 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RC_1LE1LG_1LA1RE_0LD1LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=0011 *)
Lemma bec7_095_14 : ~halts (TM_from_str "1RB0LF_1RC1LD_1RD0RG_1LE0RC_---0LF_0LA1RD_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_1LD0LG_1RE0LC_---0RF_0RA1LD_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G A F [1] [0] [0;0;1;1] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_095_15 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RG_1LE0RD_0LE0LA_1LA0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD1LG_1RE0LD_0RE0RA_1RA0LB_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_095_16 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD0RG_1LE0RD_0LE0LA_0RC1LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LF_1LD0LG_1RE0LD_0RE0RA_0LC1RA_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_095_17 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RF_1LE1RD_0LA0LE_0LA1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0LF_1RE1LD_0RA0RE_0RA1RA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_095_18 : ~halts (TM_from_str "1RB0LG_0LC0LG_1LD1LB_0LE0LB_0RF---_0RA0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_095_19 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RA0LD_1LE1LG_0LF---_0RB1LB_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_095_20 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1LC1LA_1RF1RF_1LB0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_095_21 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA0RF_1RE1RD_1LF---_1RC1RF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_1RA0LF_1LE1LD_1RF---_1LC1LF_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_095_22 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1LD_0RB1LB_0RB1RA_0RE---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_095_23 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD1LC_1RE0LE_---1RB_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_095_24 : ~halts (TM_from_str "1RB0LG_1LC1LB_1RD1LA_1RE0LD_0RE1RF_1LC1RE_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
