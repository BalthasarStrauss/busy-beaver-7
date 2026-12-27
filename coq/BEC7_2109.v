(* BEC7_2109.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2109) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2109_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1LA_0LE---_1LF0RB_1LG0LD_1RC0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2109_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1LA_0LE---_1LG1RF_1RC0LE_1LF0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2109_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0LE1LG_---1LF_0LA1LF_1RC0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2109_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LE_0LA1LF_0LG1LE_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2109_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_1LG1LF_0LA1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2109_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LE_1LF1RE_---0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2109_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RE_0LC1LB_0LA0LF_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2109_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD1RE_0LE0LF_0RC1LD_1LA1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2109_08 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LC1RD_---1LE_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RC1LD_---1RE_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2109_09 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1RC_0LA0LD_1LE1RF_0RG1RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD1LC_0RA0RD_1RE1LF_0LG1LF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2109_10 : ~halts (TM_from_str "1RB1LA_0RC1RC_0LD0RE_1LE---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LC_0RD0LE_1RE---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2109_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RE0LD_0LC0LG_1RF1RA_0RG---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LE0RD_0RC0RG_1LF1LA_0LG---_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2109_12 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RC0RD_1LE1RD_1LB0LF_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2109_13 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RD1LC_1LF1RE_1LF0LA_---1LG_0RD0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2109_14 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LF1LD_1RE0LD_0RE0RB_1LG0LA_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2109_15 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE0RA_1RF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2109_16 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LE1LD_1RE---_0RB0LA_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2109_17 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LG1LD_1LE---_0RE0RB_1RE0LF_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2109_18 : ~halts (TM_from_str "1RB1LA_1LC1LG_0LA1LD_1LE1LG_1RF---_0RF0RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_2109_19 : ~halts (TM_from_str "1RB1LA_1LC1RF_---0LD_1LE0LC_0RA0RA_0RF0RG_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2109_20 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RD1RC_1LE1RD_0LA0LE_---0LG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_0LD1LC_1RE1LD_0RA0RE_---0RG_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2109_21 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1RC_0LE0LD_1RE0RF_1LD1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1LC_0RE0RD_1LE0LF_1RD1LG_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2109_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RB_1LG0LF_1LE---_1RB1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2109_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RE_0LG1RF_0LA---_0RF1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2109_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF0LE_0RE0RD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
