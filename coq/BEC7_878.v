(* BEC7_878.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 878) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_878_00 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1LA0LF_---1LE_1LB0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_878_01 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1RB0LF_0RB1LE_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_878_02 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1RB0LF_1LD1LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_878_03 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RA0LE_1RB0LF_0LG1LE_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_878_04 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LD0RC_1RB1RE_1LA0LF_---1LG_1LE0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_878_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_1RD0RC_0LA0RE_1RD1RF_1LG---_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=01 *)
Lemma bec7_878_06 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA---_1LA1LE_0LB0LE_0LC1RG_0RF0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat D G F [1;0] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_878_07 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_---0LE_0LF1RG_1LB0LG_0RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_878_08 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA0RC_1RC0LB_1LF0LG_1RC1LE_---0LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat E C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_878_09 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RA1LD_0RA1LF_1LA1RG_0LG---_1RA0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_878_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LC1RD_1LE0RD_0LA0LF_1LG1RA_1LB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_878_11 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LA0RB_1RA1RE_0LA1LF_0LA0LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_878_12 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0RF_0LA1RD_1LA1LF_1RC0LG_0RD---") c0.
Proof. solve_bec7_vm 1000%N 2%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_878_13 : ~halts (TM_from_str "1RB1LE_0RC1LE_1RD1LC_0LB0RD_1RA0LF_1LC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_878_14 : ~halts (TM_from_str "1RB1LE_0RC1LF_0RD0RB_1LD0LE_0LA1LE_0RG1LC_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0111 *)
Lemma bec7_878_15 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD1LC_1LA0RB_0LD0LG_1RF0LA_1LF---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat G B (@nil Sym) (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_878_16 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RD_1LE0RF_1RA0LE_0RD1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LD_1RE0LF_1LA0RE_0LD1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_878_17 : ~halts (TM_from_str "1RB1LE_1LC0LD_1LE1LD_0LB---_1RF1LE_0RG0RF_0LA0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_878_18 : ~halts (TM_from_str "1RB1LE_1LC0RF_---1LD_0RE0LG_1LA0LE_1RG0RB_1RD1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E F G [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_878_19 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LE0LD_1LB1LB_1LA0RG_1RA0RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_878_20 : ~halts (TM_from_str "1RB1LE_1LC1RA_1RB0LD_0RE0LC_1RF0RG_1RB1RD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_1LB0RD_0LE0RC_1LF0LG_1LB1LD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_878_21 : ~halts (TM_from_str "1RB1LE_1RC0LF_0LD0RG_1LF0LA_0LD---_1LB0RE_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_878_22 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LC1RD_1LE0RB_1LA0LF_1LA1LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_878_23 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RB1LE_0LF1LB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_878_24 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0RG_0LD0LF_---1LE_1LE0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
