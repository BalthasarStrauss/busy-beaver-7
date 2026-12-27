(* BEC7_805.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 805) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_805_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RB_0LC1LE_1LD1LF_1LB1LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_805_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RG_0LF1LE_0LD1LA_1RB1LD_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_805_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LD_0LE0RA_1LF---_1LA1LG_0LC1RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_805_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LC0RD_0RC0LE_1LF0LG_0LE0LA_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_805_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LF1LE_0LG0RF_---1RC_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_805_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LG0LE_0RC1LE_1LA1RB_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_805_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1RA0LE_1LC0RA_1LG0LA_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_805_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RB_1RA0LE_1LF1LC_0RE0LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_805_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LE_1LF0RE_0LC1RD_1RA1LG_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_805_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LF_1LG1RE_---0LC_0LD1RA_1RA0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_805_10 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD---_1RF1RE_1RF1RD_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD---_1LF1LE_1LF1LD_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_805_11 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD---_0LE1RD_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD---_0RE1LD_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_805_12 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB0LE_0LF0LF_1RD0LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_805_13 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB0LE_0LF0LF_1RD0LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_805_14 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD0LF_1LA0RE_0RD0LA_1LC1LG_---1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_805_15 : ~halts (TM_from_str "1RB1LA_1RC1RC_0LD0RE_---1RE_1RF1RD_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_0RD0LE_---1LE_1LF1LD_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_805_16 : ~halts (TM_from_str "1RB1LA_1RC1RC_1LD0RD_0RE1RD_1LF1RE_0LG0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1RD0LD_0LE1LD_1RF1LE_0RG0RF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_805_17 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD1RC_0LE0LD_1RA0RC_1LG1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LF_1RD1LC_0RE0RD_1LA0LC_1RG1LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_805_18 : ~halts (TM_from_str "1RB1LB_1LC1RG_1LE0LD_1LE0LA_1LF1LC_0RB---_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_805_19 : ~halts (TM_from_str "1RB1LB_1RC---_1LD1RC_1LE0LD_0RF0RA_0RG1RE_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC---_1RD1LC_1RE0RD_0LF0LA_0LG1LE_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_805_20 : ~halts (TM_from_str "1RB1LB_1RC0LB_0RD1RC_0LE0RG_1RF---_1LA0LA_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_0LD1LC_0RE0LG_1LF---_1RA0RA_0LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_805_21 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LD---_1RF0LE_0LD1RC_0RF1RG_1RG1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_805_22 : ~halts (TM_from_str "1RB1LB_1RC0LG_0RD---_1RE0RC_1RF1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RG_0LD---_1LE0LC_1LF1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_805_23 : ~halts (TM_from_str "1RB1LB_1RC1LD_0LA0RC_0RE1LE_1RF0LE_0LA1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_805_24 : ~halts (TM_from_str "1RB1LB_1RC1RG_1LD0RB_1RF0LE_0LD1LC_---1LB_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LG_1RD0LB_1LF0RE_0RD1RC_---1RB_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
