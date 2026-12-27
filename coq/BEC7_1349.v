(* BEC7_1349.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1349) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1349_00 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LG_1LD0LE_1RF1LE_0RD0RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1349_01 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LA1RC_1RG1RE_1LF0RE_0LF1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RD_1RA1LC_1LG1LE_1RF0LE_0RF1RD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=10 d1=11 *)
Lemma bec7_1349_02 : ~halts (TM_from_str "1RB1LG_0RC1RC_1LD0RB_1LE0LG_0RA1LF_0LE---_1LA0LA") c0.
Proof. solve_bec7_vm 1000%N 2%nat G C C [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1349_03 : ~halts (TM_from_str "1RB1LG_1LC---_1RD0LD_1LE0RD_0LF1LE_1RC1LA_1RE0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1349_04 : ~halts (TM_from_str "1RB1LG_1LC0LE_1RD1LC_1LA0RD_---1LF_0RG0LG_0LA0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1349_05 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RE0LD_0LC---_1LB0RF_1RA1RG_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LE0RD_0RC---_1RB0LF_1LA1LG_0LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1349_06 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RE0LD_0LC0RA_1LB1RF_1RG1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LE0RD_0RC0LA_1RB1LF_1LG1LC_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1349_07 : ~halts (TM_from_str "1RB1LG_1LC0RD_0LF1LD_1RE0RB_1LF1RD_1LA0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1349_08 : ~halts (TM_from_str "1RB1LG_1LC0RE_---0LD_1RA0LE_1RF0RB_1LG1RB_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1349_09 : ~halts (TM_from_str "1RB1LG_1LC0RE_1RD1LC_1LA0RD_0LF0RD_1LF0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1349_10 : ~halts (TM_from_str "1RB1LG_1LC1RC_1LD1LC_1RE0LC_1LA0RF_0RE1RD_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1349_11 : ~halts (TM_from_str "1RB1LG_1RC---_0RD0RB_0RE1RG_1LF1RE_0LG0LF_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0LD0LB_0LE1LG_1RF1LE_0RG0RF_1LD0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1349_12 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LF_0LA1LE_0LD1RC_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1349_13 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RA_---1LE_1RD0LF_1LG0LD_1LA0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1349_14 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RF_---1LE_0LC1RC_1LG0RB_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1349_15 : ~halts (TM_from_str "1RB1LG_1RC0RC_1LD0RB_0LF0LE_0LG0LD_1LG---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1349_16 : ~halts (TM_from_str "1RB1RA_0LC1LE_---1LD_0LE0LC_0LF1LE_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1349_17 : ~halts (TM_from_str "1RB1RA_1LC0LE_0RA1LD_1LC0LD_0RG1RF_0RG---_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RE_0LA1RD_1RC0RD_0LG1LF_0LG---_1LC0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1349_18 : ~halts (TM_from_str "1RB1RA_1LC0LE_0RB1LD_0LB0LG_1RF1LE_0RA0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1349_19 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1LA1RF_1RG1RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1RA1LF_1LG1LC_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1349_20 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_0RA1RF_1LD0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_0LA1LF_1RD0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1349_21 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_0LD1RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_0RD1LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1349_22 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RC0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LC0LG_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1349_23 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RF1LD_0LE0LD_1LA0RG_1RG0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_1LF1RD_0RE0RD_1RA0LG_1LG0RA_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1349_24 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RG1LD_1RB0LD_1LC1RF_1RA0RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LG1RD_1LB0RD_1RC1LF_1LA0LC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
