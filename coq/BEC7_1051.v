(* BEC7_1051.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1051) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1051_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0LE1LF_---0RB_1LG0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1051_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0RD1LE_1LF0LF_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1051_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_0LG1LF_0LA1LF_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1051_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_0RF1RD_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1051_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LG_0LF0LE_0RB---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1051_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RC1LE_0RE0LF_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1051_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LE_0LF1LE_1LG---_0RA1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1051_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RF_1LE---_0LF0LD_1LG0RC_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1051_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RF_1LE---_0LF1LD_0RG0LG_0LA1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1051_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RG_1LE0RD_0LE1LF_0LA---_0RG1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1051_10 : ~halts (TM_from_str "1RB1LA_0RC0RE_0RD1LD_0LE---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_0LD1RD_0RE---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1051_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RE0LD_0LC1LC_1RF1RF_1RG---_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LE0RD_0RC1RC_1LF1LF_1LG---_1RD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_1051_12 : ~halts (TM_from_str "1RB1LA_1LC0RB_0LC0LD_0RE1RG_1RF---_0RG1RE_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LB_0RC0RD_0LE1LG_1LF---_0LG1LE_0RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1051_13 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RD1RC_1RE0RG_1LF1RE_0LA0LF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LD1LC_1LE0LG_1RF1LE_0RA0RF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1051_14 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RE1RD_1RF1RC_0LE0LA_0RG---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_1LE1LD_1LF1LC_0RE0RA_0LG---_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1051_15 : ~halts (TM_from_str "1RB1LA_1LC0RD_0RE1RD_0LA1RC_1RF---_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0LE1LD_0RA1LC_1LF---_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1051_16 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LF1RA_1RE0LD_0RE0RB_1LG0LA_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1051_17 : ~halts (TM_from_str "1RB1LA_1LC1LE_1LD1LD_1LA0LG_1RF0LE_0RF0RB_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1051_18 : ~halts (TM_from_str "1RB1LA_1LC1LE_1LG1LD_1LA---_1RF0LE_0RF0RB_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1051_19 : ~halts (TM_from_str "1RB1LA_1LC1LE_1LG1LD_1LE0LE_1RF0LE_0RF0RB_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1051_20 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LB1LD_1RE0LA_0RE0RC_0LG0LF_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1051_21 : ~halts (TM_from_str "1RB1LA_1LC1LF_1RD1LC_1RE0RD_0LB0RE_0LG0LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1051_22 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RE1RD_---1RC_1RF0RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LE_0LE1LD_---1LC_1LF0LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1051_23 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1RC_0LE0LD_1RE0RF_1LD1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1LC_0RE0RD_1LE0LF_1RD1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1051_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1LA_1LF---_1LA0RG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
