(* BEC7_1142.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1142) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1142_00 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LD0LC_1RA0RF_1RB1RF_0RG0LE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RD0RC_1LA0LF_1LB1LF_0LG0RE_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1142_01 : ~halts (TM_from_str "1RB1LE_1RC---_0LC1LD_0LE1RD_0LA0LF_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 1000%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1142_02 : ~halts (TM_from_str "1RB1LE_1RC0LE_1LD---_1RF1LB_1RF0LA_1RG1LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=01 *)
Lemma bec7_1142_03 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD0RG_0LG0LA_0LF1LA_1LB---_0RC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1142_04 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA0RC_0LF1RB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1142_05 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LE_0LF0RB_1LA0LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1142_06 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LF_0LD0LC_0LG0RB_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1142_07 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LF_1RA0LD_0LG0RB_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1142_08 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0RG_0LB0LF_1RG1LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1142_09 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0RG_0LF1LB_1LD0LF_---1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1142_10 : ~halts (TM_from_str "1RB1LF_0LB1LC_0LD1RE_1RE1RF_1RB0RE_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1142_11 : ~halts (TM_from_str "1RB1LF_0LC1LF_0LD1LB_1LE1RB_1RC---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1142_12 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD0RB_0LD0LE_1LE1RA_0LA0LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F C B [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1142_13 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1LC_0LE0RD_0LA1LF_1LG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1142_14 : ~halts (TM_from_str "1RB1LF_0RC1RA_1RD0RC_1RE0RG_1LB1RD_1LA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LA_1LD0LC_1LE0LG_1RB1LD_1RA0RF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1142_15 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD0RA_1LE1RF_1RB0LE_1RG1LE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD0LA_1RE1LF_1LB0RE_1LG1RE_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1142_16 : ~halts (TM_from_str "1RB1LF_1LC---_1RD1LC_1RE0RD_0LF0RG_0LA1LE_0LG1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=10 *)
Lemma bec7_1142_17 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RD0RC_1RE1RC_0LA0RG_1LA0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RE_1LD0LC_1LE1LC_0RA0LG_1RA0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D F F [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1142_18 : ~halts (TM_from_str "1RB1LF_1LC1LD_1LA0LB_1RE1LD_0LF0RE_0RD1LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1142_19 : ~halts (TM_from_str "1RB1LF_1LC1LG_1LD0LB_1RE1LC_1RF0RF_0LA0RE_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1142_20 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RG_1LE1RD_---0LF_1LA0LD_1RC1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=11 *)
Lemma bec7_1142_21 : ~halts (TM_from_str "1RB1LG_0LC1RD_0LE0LD_0RB0RD_1RF---_1LA1LF_0LF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F D B [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_1142_22 : ~halts (TM_from_str "1RB1LG_0RC1RA_0LD0RF_1LE---_1RB0LE_1LA0RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LA_0RD0LF_1RE---_1LB0RE_1RA0LA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1142_23 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD0LC_1RE0LC_1LA0RF_0RE1RD_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1142_24 : ~halts (TM_from_str "1RB1LG_1LC---_---1RD_1RE1LD_1RF0RE_0LG1LC_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
