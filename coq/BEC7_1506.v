(* BEC7_1506.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1506) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1506_00 : ~halts (TM_from_str "1RB1LE_1RC0LF_0LD0RG_1LF0LA_1LA---_1LB0LD_0RC0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1506_01 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RG_---1LA_1LA1RD_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1506_02 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RG_1RF1LA_1LD---_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_1506_03 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD0RE_1RE0LD_0LF0LG_1RB1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD0LE_1LE0RD_0RF0RG_1LB1RA_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1506_04 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RB_---0LA_0RC0LF_0LE0LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1506_05 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RA1LA_1RF0RA_1RC0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1506_06 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA1RG_0LF1LC_1LD0LF_---0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1506_07 : ~halts (TM_from_str "1RB1LE_1RC1RD_0RD0RC_1LA1RD_---0LF_0LG1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1506_08 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD1LD_1LE1RD_0LE1LA_---1RG_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD1RD_1RE1LD_0RE1RA_---1LG_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1506_09 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RD1LD_0LE0LF_1RA---_1LG0LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1506_10 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RE1LD_0LC0LF_1RB1LE_1LG0LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1506_11 : ~halts (TM_from_str "1RB1LF_0LC1RE_---1LD_1LA0LG_0RE0RA_0LB0LG_1RB0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1506_12 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD0LG_1LE1RC_1RB1RA_1LD0LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_1LD0RG_1RE1LC_1LB1LA_1RD0RF_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1506_13 : ~halts (TM_from_str "1RB1LF_0RC1RA_1RD0RG_1RE1RD_1LA1RG_1LA0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LA_1LD0LG_1LE1LD_1RA1LG_1RA0RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D F A [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1506_14 : ~halts (TM_from_str "1RB1LF_1LC---_0LC0LD_1RD1RE_1LC0RF_0RE1RG_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_0RC0RD_1LD1LE_1RC0LF_0LE1LG_0LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1506_15 : ~halts (TM_from_str "1RB1LF_1LC1RA_0LG0LD_0LE0LC_1RF1RA_0RE0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0RG0RD_0RE0RC_1LF1LA_0LE0LA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1506_16 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_0LB1RE_1RF---_0LG0RC_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_0RB1LE_1LF---_0RG0LC_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1506_17 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0RC_0LE1RA_1LD---_1LA1LG_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1506_18 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RE_0LE1LD_1LA0RC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1506_19 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0RG_1LE0LF_---1RF_1LA1LD_0LA1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1506_20 : ~halts (TM_from_str "1RB1LF_1RC0RC_0LD0RB_1RE1LC_1LF---_1LA1LG_0RG0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1506_21 : ~halts (TM_from_str "1RB1LF_1RC1LB_0LD0RC_1RB1RE_1RF0LG_1LD0LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1506_22 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD1LC_1LE0RD_0LB0LA_1RD0LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1506_23 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD1RC_1LE0RC_0RA0LF_0LE1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD1LC_1RE0LC_0LA0RF_0RE1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1506_24 : ~halts (TM_from_str "1RB1LG_0LC0LF_1LE1RD_0RB0RD_0LG1LF_1RD1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
