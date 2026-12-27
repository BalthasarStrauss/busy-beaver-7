(* BEC7_1012.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1012) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1012_00 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RB0LE_1LA0LF_0LG1RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1012_01 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RC0LE_1RC0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1012_02 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RG_0LE1LD_1LF0LB_1LB1RE_---0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F G C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1012_03 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_0LF0LE_1LG---_0LC1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1012_04 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RD0RC_1LA0LG_0LF---_0RD1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1012_05 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LC0LD_1RE1RB_0RF1RG_1LD1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_0RC0RD_1LE1LB_0LF1LG_1RD1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1012_06 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LD0LC_1LE0LG_1LA1LG_1RB0RB_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1012_07 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RE0LD_1LB0LG_0RB0RA_1RA0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LE0RD_1RB0RG_0LB0LA_1LA0LA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1012_08 : ~halts (TM_from_str "1RB1LE_1LC1LF_1RD0RC_1LA0LE_0LD0RG_1RC1LF_0RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1012_09 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LD0LC_1RA0RG_0RD0RF_---1RE_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RD0RC_1LA0LG_0LD0LF_---1LE_1LD0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1012_10 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0RC_0LB1LG_1RF0LD_0LA1LF_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1012_11 : ~halts (TM_from_str "1RB1LE_1RC0LC_1RD0RC_0LA1LD_1LF1RD_0LG---_0LE1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1012_12 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RG_1LF1LA_1LD---_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1012_13 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD0RG_1RE0LB_1LF1RD_0LA0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LB_0LD0LG_1LE0RB_1RF1LD_0RA0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1012_14 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1LF_0LE1RD_1RB1LC_0LG1LA_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat C B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1012_15 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RA0LE_1RG0LF_0RE---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1001 *)
Lemma bec7_1012_16 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD1RD_---1RE_0RB0LF_0LG0RF_1LA0RE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E C (@nil Sym) (@nil Sym) [1;0;1;1] [1;0;0;1] [1;1;0;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1012_17 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0RE0LG_0LF0RB_1LA0LE_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1012_18 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LE1RC_0LF0RA_1LA1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1012_19 : ~halts (TM_from_str "1RB1LE_1RC1LE_1RD0RC_0LB1RE_1LG1LF_0LA1LE_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_1012_20 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LA1LD_1LF1RD_0LG1LG_0LB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1012_21 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD1RC_1LE0LD_1RF1LA_0RA0RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD1LC_1RE0RD_1LF1RA_0LA0LA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1012_22 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_1RC0LE_1RA1RC_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1012_23 : ~halts (TM_from_str "1RB1LF_0LC0RF_1LE1LD_1LE1LG_1RB0LC_0RB1RE_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1012_24 : ~halts (TM_from_str "1RB1LF_0LC1LF_0LD1LB_1LE1LB_1LF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
