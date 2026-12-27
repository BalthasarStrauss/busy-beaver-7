(* BEC7_1819.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1819) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1819_00 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LD0LB_1RE1LC_0RA0RE_1LA0LG_1RB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1819_01 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LD0LB_1RE1LC_0RA0RE_1LA0LG_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_1819_02 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LD0LC_1RE0LB_1RF0RA_1RG0LE_1LB---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C A (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1819_03 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RE0RA_0RC---_1RF0RC_1LG1RE_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1LE0LA_0LC---_1LF0LC_1RG1LE_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1819_04 : ~halts (TM_from_str "1RB1RD_1LC1RB_0LD0LC_1RE1LD_1RF0RG_1LA---_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0RD0RC_1LE1RD_1LF0LG_1RA---_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1819_05 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LC_0RA1LE_1LC0RF_0RC0RG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RC_0LA1RE_1RC0LF_0LC0LG_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1819_06 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LA0LF_0LG0RF_1LD---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1819_07 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_1RB0LF_---1LD_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1819_08 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1RE0LF_1LA0LG_---1LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1819_09 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LD0RG_0LD1LE_---0LF_1RF1RA_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RB_1RD0LG_0RD1RE_---0RF_1LF1LA_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_1819_10 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LD0RC_0RB1LE_0LA0RD_1LB0LG_0LF---") c0.
Proof. solve_bec7_vm 1000%N 4%nat F C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1819_11 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD1RD_0RF1LE_0LD0LE_1RG0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_0RD1LD_0LF1RE_0RD0RE_1LG0LD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G E E (@nil Sym) (@nil Sym) [0;0;1;0] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=01 d1=01 *)
Lemma bec7_1819_12 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RD0LD_1RA1LD_0RF1LF_1LA0LF_0RB---") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G G [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1819_13 : ~halts (TM_from_str "1RB1RE_0RC---_0LC0LD_1RA1LD_1RF0RF_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_0RC0RD_1LA1RD_1LF0LF_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1819_14 : ~halts (TM_from_str "1RB1RE_0RC0RC_1RD1LC_1LA0RD_0LG1LF_1RC0LE_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1819_15 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_0LA1RG_1LF0RE_0LF0LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_0RA1LG_1RF0LE_0RF0RA_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1819_16 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_0LC1RG_1LF0RE_0LF0LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_0RC1LG_1RF0LE_0RF0RA_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1819_17 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RG_1RC---_1LF0RE_0LF0LA_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LG_1LC---_1RF0LE_0RF0RA_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1819_18 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RE0LD_0LC1LB_0RB1RA_1RB0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_0LE0RD_0RC1RB_0LB1LA_1LB0LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1819_19 : ~halts (TM_from_str "1RB1RE_1LC1RB_0RD0LC_0LE1RA_1LF0RG_1LC0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_0LD0RC_0RE1LA_1RF0LG_1RC0LF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1819_20 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_0LE1LC_1RF0RG_0LE0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_0RE1RC_1LF0LG_0RE0LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1819_21 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1LE1LC_0RF0RA_1LD1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1RE1RC_0LF0LA_1RD1LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1819_22 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LG0LD_1RE1RB_1RA0RF_0RB1RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0RG0RD_1LE1LB_1LA0LF_0LB1LD_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1819_23 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RD_1LA0RG_1LF0RE_0LF0LA_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LD_1RA0LG_1RF0LE_0RF0RA_0RC0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1819_24 : ~halts (TM_from_str "1RB1RE_1RC0LB_1RD0RG_1LA0RB_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RB_1LD0LG_1RA0LB_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
