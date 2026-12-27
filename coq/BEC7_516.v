(* BEC7_516.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 516) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_516_00 : ~halts (TM_from_str "1RB---_0LB1LC_1RD0LC_0RF1RE_1RA1RG_1RF1RG_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1LD0RC_0LF1LE_1LA1LG_1LF1LG_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_516_01 : ~halts (TM_from_str "1RB---_0LC0RB_0RA1RD_1RE0LG_0LF1LG_0RA0LE_1LE0RC") c0.
Proof. solve_bec7_vm 1000%N 4%nat E B B [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_516_02 : ~halts (TM_from_str "1RB---_0LC0RF_1RD1LC_1RE0RD_0LB0RE_1LG0LF_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_516_03 : ~halts (TM_from_str "1RB---_0LC1LF_1LG1LD_0RE0LA_0RB1LA_1RG1LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_516_04 : ~halts (TM_from_str "1RB---_0LC1LG_0LE1LD_0LC1LA_1RF1LC_1RB0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=0 d1=1 *)
Lemma bec7_516_05 : ~halts (TM_from_str "1RB---_0LC1RA_1LA1LD_0LC0RE_0RF1RF_1LG0RF_0LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_1RA1RD_0RC0LE_0LF1LF_1RG0LF_0RG1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_516_06 : ~halts (TM_from_str "1RB---_0LC1RG_0RD1RC_1LE0RC_0LE0LF_1RA1RD_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_0LD1LC_1RE0LC_0RE0RF_1LA1LD_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_516_07 : ~halts (TM_from_str "1RB---_0RC0LD_0LD1RB_1LE1LC_1LF1LA_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 1000%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_516_08 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LF_0LE0LG_1RC1LE_1RB1LF_1LF1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_516_09 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RC_0LD1LE_1LF1LA_1LG1LE_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LC_0RD1RE_1RF1RA_1RG1RE_0LE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_516_10 : ~halts (TM_from_str "1RB---_0RC1LD_1LA0LD_1LE1LD_1RF0LE_0RF0RG_1LC1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_516_11 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RB_0LB0LE_0LF1LA_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_516_12 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RC_0LD0LE_1RF0RG_0RG0RA_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LC_0RD0RE_1LF0LG_0LG0LA_0RC1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_516_13 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0RB_1LE1RC_0RF0LE_0LG1RA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1LD0LB_1RE1LC_0LF0RE_0RG1LA_1RE0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_516_14 : ~halts (TM_from_str "1RB---_1LB1RC_1RB1LD_1LC0LE_0RF0LD_1RF0RG_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_1LB1RD_1RC0RE_0LF0RD_1LF0LG_1LA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_516_15 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LG_1RF0LE_0RF1RA_0LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RG_1LF0RE_0LF1LA_0RG1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_516_16 : ~halts (TM_from_str "1RB---_1LC0RG_1LF1LD_0LE1LG_0RB1RE_0RD0LF_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF1RD_0RE1RG_0LB1LE_0LD0RF_0LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_516_17 : ~halts (TM_from_str "1RB---_1LC1LD_1LA1LB_0LG0LE_1RF1LE_0RF0RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_516_18 : ~halts (TM_from_str "1RB---_1LC1LF_1LE0LD_0RD0RB_1LA0LG_1RD0LF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_516_19 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1LF0RG_1LD1RF_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_1RF0LG_1RD1LF_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_516_20 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1RE0RG_1LF0RD_1RB0LA_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1LE0LG_1RF0LD_1LB0RA_1RF1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_516_21 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE1LE_0RF1RE_1RA0RG_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE1RE_0LF1LE_1LA0LG_1LF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_516_22 : ~halts (TM_from_str "1RB---_1LC1RD_1RB1LC_0RG0RE_0LF0LE_1RD1LE_1RA0RD") c0.
Proof. solve_bec7_vm 1000%N 4%nat E G D [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_516_23 : ~halts (TM_from_str "1RB---_1LC1RF_0RC0LD_1LE1LG_1LA1LG_0RB1RF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_516_24 : ~halts (TM_from_str "1RB---_1RC0LC_1LD1RF_0LA0LE_0RF1RE_1LG0RE_0LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_1RD1LF_0RA0RE_0LF1LE_1RG0LE_0RG1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
