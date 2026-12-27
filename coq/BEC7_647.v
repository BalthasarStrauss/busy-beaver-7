(* BEC7_647.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 647) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_647_00 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD1LF_1LA0LE_---1RA_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_647_01 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD0RC_1LB1RC_0RG1LF_1LE0LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_1LD0LC_1RB1LC_0LG1RF_1RE0RF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_647_02 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LA_1LB1LA_1RB0RF_1RB0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RA_1RB1RA_1LB0LF_1LB0LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_647_03 : ~halts (TM_from_str "1RB0LC_1LC---_0LD1LC_1RE1LD_0RF0RE_1LG1RF_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_647_04 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LD0RF_1LB0LE_0LG0LD_0RC0RA_0RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat D F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_647_05 : ~halts (TM_from_str "1RB0LD_0RC0LB_1LD1RC_1LE0RA_1RG0RF_1LB1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RB_1RD1LC_1RE0LA_1LG0LF_1RB1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_647_06 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC0LA_1LE1RE_1LA---_1RG0LF_0RG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_647_07 : ~halts (TM_from_str "1RB0LD_1LB1LC_1RA---_1RE1LD_1RF0RE_1LG0RF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_647_08 : ~halts (TM_from_str "1RB0LD_1LC---_0RA1LC_0LE1LF_1RF1LC_1RG1LD_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_647_09 : ~halts (TM_from_str "1RB0LD_1LC---_0RE1LD_1LE0LD_0RF0RA_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_0LE1RD_1RE0RD_0LF0LA_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_647_10 : ~halts (TM_from_str "1RB0LD_1RC0RE_1RD1LF_1LA0LE_0RB0LC_1LG1LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_647_11 : ~halts (TM_from_str "1RB0LD_1RC1LD_1LA1RC_1LE1LD_0LF---_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_647_12 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LF1LC_1RC1RA_---1RG_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RF1RC_1LC1LA_---1LG_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_647_13 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD1LF_1LA1LB_---1LD_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_647_14 : ~halts (TM_from_str "1RB0LE_0LC1RE_1LD1RC_---1LA_1LF1LE_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_647_15 : ~halts (TM_from_str "1RB0LE_0LC1RG_1RE0RD_1RC---_0LF0RB_1LA1LF_0LD0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_647_16 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD0LE_0LC1LF_1LA---_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_647_17 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD1LB_0RE0LD_0LF1RF_0RB1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1RD1RB_0LE0RD_0RF1LF_0LB1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_647_18 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LD0LC_1RA0RF_1RB1RF_0RG0LE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1RD0RC_1LA0LF_1LB1LF_0LG0RE_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_647_19 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1RA_1LF1LC_---0LB_1RG1LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_647_20 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1LB0LF_1LG1LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_647_21 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1LF0LG_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_647_22 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1RE_0LF1LG_---1RG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_647_23 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0RC_0RG0LE_---1LF_1LA0LF_1RB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_647_24 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RC_1LA0RC_1LG0RF_0LE---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
