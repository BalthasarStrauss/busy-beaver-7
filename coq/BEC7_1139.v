(* BEC7_1139.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1139) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1139_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LF_---1RF_0LG1LF_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1139_01 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD---_1LD1RE_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD---_1RD1LE_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1139_02 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD1RC_1LE0RD_0LE0LA_1RG0RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LF_1LD1LC_1RE0LD_0RE0RA_1LG0LC_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1139_03 : ~halts (TM_from_str "1RB1LA_1LA1LC_1RE0LD_0LC---_1LB1RF_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1139_04 : ~halts (TM_from_str "1RB1LA_1LA1RC_---0RD_1LD1RE_0RF1RE_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1LC_---0LD_1RD1LE_0LF1LE_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1139_05 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LA1LD_0LE0RA_1RA---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 1000%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1139_06 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LE1LD_1RE---_0RB0LA_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1139_07 : ~halts (TM_from_str "1RB1LA_1LC0LG_0LA0LD_0LE1RF_1RF---_0RB0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1139_08 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RE0RD_1LE0LD_0LB0LF_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1139_09 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RG1RD_0RE1RD_1LF1RE_0LA0LF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LG1LD_0LE1LD_1RF1LE_0RA0RF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1139_10 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0RD0LE_0RF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1139_11 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_1LE1LF_0RD---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1139_12 : ~halts (TM_from_str "1RB1LA_1LC1RB_1LD0LC_0RE1RB_0RG1RF_0RE---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LB_1RD0RC_0LE1LB_0LG1LF_0LE---_0RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1139_13 : ~halts (TM_from_str "1RB1LA_1LC1RC_0LA0RD_0RE1RD_1RF---_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LC_0RA0LD_0LE1LD_1LF---_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1139_14 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LC1RD_1RE1RC_1LF0RE_0LF0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_0RC1LD_1LE1LC_1RF0LE_0RF0RA_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1139_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1LA_0LF---_1RG1LE_1LG1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1139_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_0RF1LE_0LF0RC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1139_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0LE1LD_1LF0LG_1LA0RD_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1139_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0LE1LD_1LF0RC_1LG0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1139_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RC_1RC1LE_0LF0RA_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1139_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1RB1LE_0LF1RA_0LG---_0RC1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1139_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_0LG1LC_0LF1LA_0RA---_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1139_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_1LF1LE_0LF1RB_1LG0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1139_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LC_1RE1LG_0RF0LA_1LF0LD_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1139_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LE_1RA1LE_0LC0RF_0RA1RG_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
