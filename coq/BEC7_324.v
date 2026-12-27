(* BEC7_324.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 324) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_324_00 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD1LA_1RE1LD_0LC0RE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_324_01 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LA_1RE1LD_0LC0RE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_324_02 : ~halts (TM_from_str "1RB0LF_1LC0RG_---0LD_1RD0RE_1LE1RA_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G A [1] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_324_03 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LE1LD_1RE---_1RA0LA_1LA1LF_0RB1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_324_04 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RA1LD_1LE0RC_1LC---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_324_05 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA0LD_0RE1LC_0LB0RD_1LE1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_324_06 : ~halts (TM_from_str "1RB0LF_1LC1RG_0RD0LC_1LB1RE_1RF0RA_1RC0RD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_0LD0RC_1RB1LE_1LF0LA_1LC0LD_---0LC")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E C (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_324_07 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RE1RD_1RE1RC_1LA0RC_0LA1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_1LE1LD_1LE1LC_1RA0LC_0RA1RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_324_08 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD1LG_1RE0RC_0LA1LB_1LB1LE_---1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_324_09 : ~halts (TM_from_str "1RB0LF_1RC0RF_1RD0RB_1LE0LG_1LA0LE_0RD1LB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1LD0LB_1RE0RG_1RA0RE_0LD1RB_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_324_10 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1LG0LA_1LD1LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_324_11 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1RE_1LA0LG_---1LE_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_324_12 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LB_1RD1LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_324_13 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LG_1RF0LB_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_324_14 : ~halts (TM_from_str "1RB0LF_1RC1LF_1LD0RG_1RE0RE_1LF1RD_1LB0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RF_1RD0LG_1LE0LE_1RF1LD_1RB0RA_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_324_15 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD---_1RE0RC_0LA1RC_1LF0LG_0LB0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_324_16 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD1RG_1LE1RD_0LA0LE_0RC1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LF_0LD1LG_1RE1LD_0RA0RE_0LC1RA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_324_17 : ~halts (TM_from_str "1RB0LG_0LC1LF_1RD1LC_0LE0RD_0RC1LF_0LA1RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_324_18 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LC_1RE1LE_1RB1LF_1LC0LA_0LC---") c0.
Proof. solve_bec7_vm 1000%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_324_19 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LA0LD_0LE0LC_0RF---_1RF0RB_1RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1RA0RD_0RE0RC_0LF---_1LF0LB_1LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_324_20 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LD0LC_1RE0LG_1RA1RF_0RE---_0RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_1RD0RC_1LE0RG_1LA1LF_0LE---_0LE1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_324_21 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RB_1LF0LE_0LD1LC_0LA1RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LB_1RF0RE_0RD1RC_0RA1LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_324_22 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RE1LE_0LF1RB_0RB0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_324_23 : ~halts (TM_from_str "1RB0RA_0LC0LA_0LD1LC_1RE0LF_1RA1LE_1LG1LD_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_324_24 : ~halts (TM_from_str "1RB0RA_0LC0LB_1LE0RD_1RC0LA_1LG1LF_0LB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
