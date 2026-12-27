(* BEC7_1226.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1226) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1226_00 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RD1LC_1RE0RD_0LB1LC_1RB0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1226_01 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LE_0LA1LC_0RF1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1226_02 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RA_1LF1LE_0LF0RD_1LA0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1226_03 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RE_0LA1LC_0LE1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1226_04 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RE_1RB1LE_1LF0RD_1RA---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1226_05 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_0RB1LE_0LF0LF_1LA0LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1100 *)
Lemma bec7_1226_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RD0LD_1LE1LB_1LF0RF_1LA1LG_0LC---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C B (@nil Sym) (@nil Sym) [1;1;1;0] [1;1;0;0] [1;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1226_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF---_1RG0RB_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF---_1LG0LB_1RD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1226_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF1RG_1LG0RB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF1LG_1RG0LB_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1226_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF1RG_1RF0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF1LG_1LF0LB_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1226_10 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RC1RF_1RG0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LC1LF_1LG0LA_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1226_11 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RC0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LC0LG_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1226_12 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RC1RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LC1LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1226_13 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RA1RF_1LG0RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LA1LF_1RG0LC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1226_14 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0RG0RF_0RG---_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0LG0LF_0LG---_1LD0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1226_15 : ~halts (TM_from_str "1RB1RA_1LC1LG_---1LD_0LE0LD_1LF1LC_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1226_16 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RA1LD_1LC0LD_0RF0RE_1RC1RG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LE_0LA1RD_1RC0RD_0LF0LE_1LC1LG_---1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1226_17 : ~halts (TM_from_str "1RB1RC_0LA0RA_0RD1RC_0RE---_1LF0RE_0LF0LG_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LA_0LD1LC_0LE---_1RF0LE_0RF0RG_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1226_18 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD1RA_---1LE_1RB0LE_0RA1RG_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LF_1RD1LA_---1RE_1LB0RE_0LA1LG_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1226_19 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0RC_0RE---_1LF0RE_0LF0LG_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LG_1LD0LC_0LE---_1RF0LE_0RF0RG_1RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_1226_20 : ~halts (TM_from_str "1RB1RC_0LA1RG_0LD0LC_1LE1LC_1RF---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 1000%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1226_21 : ~halts (TM_from_str "1RB1RC_0LC1RA_0RA1RD_1LE0RC_0LF0LE_1RG0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1LA_0LA1LD_1RE0LC_0RF0RE_1LG0RG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1226_22 : ~halts (TM_from_str "1RB1RC_1LA---_1RF0RD_1LE1RD_0LC0LE_0RG1RB_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_1LF0LD_1RE1LD_0RC0RE_0LG1LB_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1226_23 : ~halts (TM_from_str "1RB1RC_1LA0RG_---0RD_1LE1RD_0LF0LE_1RA0RD_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LG_---0LD_1RE1LD_0RF0RE_1LA0LD_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_1226_24 : ~halts (TM_from_str "1RB1RC_1LC---_1LE0LD_1LB1RG_1RF1LB_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.
