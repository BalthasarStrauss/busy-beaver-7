(* BEC7_1319.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1319) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1319_00 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD1RC_0RE0LD_0LC1RF_0RA1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD1LC_0LE0RD_0RC1LF_0LA1LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1319_01 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LE1RD_1LE1RD_0RB0LE_1LA0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RE1LD_1RE1LD_0LB0RE_1RA0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1319_02 : ~halts (TM_from_str "1RB0RG_1LC1RG_---1LD_1LE1RA_1LF1RE_0RD0LF_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LG_---1RD_1RE1LA_1RF1LE_0LD0RF_1LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1319_03 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD1RC_0RE0LD_0LC1RF_0RA0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD1LC_0LE0RD_0RC1LF_0LA0RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1319_04 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0RA_1LE0RC_0LA0LF_0LE0RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD0LA_1RE0LC_0RA0RF_0RE0LD_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1319_05 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RA_1RC0LE_1LF0LE_1RB1LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1LA_1LC0RE_1RF0RE_1LB1RD_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1319_06 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RC_0RE0LD_0LC1RF_0RA0RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1LC_0LE0RD_0RC1LF_0LA0LB_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1319_07 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD1RC_1RA0RE_1LF1RE_0LD0LF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LC_1RD1LC_1LA0LE_1RF1LE_0RD0RF_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1319_08 : ~halts (TM_from_str "1RB0RG_1RC1RA_1RD0LD_1LE1LC_1RF1RC_1LA1LF_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1319_09 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1LA_1LE1RD_0RC0LE_1RA0LG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD1RA_1RE1LD_0LC0RE_1LA0RG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1319_10 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1RC_0RE0LD_1LC1RF_1LA0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD1LC_0LE0RD_1RC1LF_1RA0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1319_11 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0RG_1RE---_1LF1RE_1LA0LF_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_0LD0LG_1LE---_1RF1LE_1RA0RF_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1319_12 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RD_1RE1RD_1LF---_1LG0RF_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LD_1LE1LD_1RF---_1RG0LF_0RG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1319_13 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RG_0RE---_1LF0RE_0LF0RB_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LG_0LE---_1RF0LE_0RF0LB_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1319_14 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RG_0RE1RG_1LF0RE_0LF0RB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LG_0LE1LG_1RF0LE_0RF0LB_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1319_15 : ~halts (TM_from_str "1RB1LA_0LB1RC_1RD0RG_1RE---_1LF0RE_0LF0LA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_1LD0LG_1LE---_1RF0LE_0RF0RA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1319_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_0LG1RD_1LE---_1RA0LF_0LE1LD_0RE0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1319_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LA0LF_1LE1LG_1LD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1319_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LG_1RA1RG_1LF0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1319_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LE_1LF0LG_1LA1RD_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1319_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1RA_1LF0LE_1LG0RC_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1319_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE0LD_1LC---_1RG1LF_1LA1LB_0LF0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1319_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RG1LD_0LE1RF_1LF---_1RG0LA_0LE1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1319_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LB0LE_1RF0LG_0LB1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1319_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LC0LE_1LG0LF_1LC1LE_1LF---") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.
