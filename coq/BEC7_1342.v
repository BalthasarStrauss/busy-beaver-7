(* BEC7_1342.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1342) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1342_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1RC_0RE0LD_1LC1RF_1RA0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1LC_0LE0RD_1RC1LF_1LA0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1342_01 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LD1RC_1LE0LD_0RE1RF_0RA1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LG_1RD1LC_1RE0RD_0LE1LF_0LA1RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1342_02 : ~halts (TM_from_str "1RB0RG_1LC1LD_0RD0LC_0LE1RF_1LC1RE_0RA1LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RD_0LD0RC_0RE1LF_1RC1LE_0LA1RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1342_03 : ~halts (TM_from_str "1RB0RG_1LC1LE_1LD1RC_0RB0LD_1LA0RF_---1RE_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RE_1RD1LC_0LB0RD_1RA0LF_---1LE_0RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=01 *)
Lemma bec7_1342_04 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_0LB1RE_1RF---_0LA0RC_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_0RB1LE_1LF---_0RA0LC_1RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1342_05 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0RE0RB_1RF---_0RA1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0LE0LB_1LF---_0LA1RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1342_06 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_1LB0RE_---1LF_1RF0RA_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_1RB0LE_---1RF_1LF0LA_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1342_07 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LA0LC_0RE0RG_---1RF_0LD1RE_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LD_1RA0RC_0LE0LG_---1LF_0RD1LE_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1342_08 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_1RF0RA_1LG---_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_1LF0LA_1RG---_0RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1342_09 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD1RC_1LE0LD_0RE1RF_0RA1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD1LC_1RE0RD_0LE1LF_0LA1RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1342_10 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RC_0RE0LD_1LC1RF_0LE0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1LC_0LE0RD_1RC1LF_0RE0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1342_11 : ~halts (TM_from_str "1RB0RG_1RC1LB_0LD1LC_1RF1LE_1LD0RC_1RG0RF_---1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1342_12 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_1RB0LE_0LF1LC_1LB0RD_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1342_13 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD1RG_1LE1RD_1LA0LE_0LC---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LF_1LD1LG_1RE1LD_1RA0RE_0RC---_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1342_14 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0RG_1RE---_1LF1RE_0RB0LF_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_0LD0LG_1LE---_1RF1LE_0LB0RF_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1342_15 : ~halts (TM_from_str "1RB1LA_0LA1RC_1LD0RD_0RE1RD_1LF1RE_0LG0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1RD0LD_0LE1LD_1RF1LE_0RG0RF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1342_16 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD1RF_1RE---_0RF1RE_1LG0RE_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD1LF_1LE---_0LF1LE_1RG0LE_0RG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1342_17 : ~halts (TM_from_str "1RB1LA_0LB1RC_0LA0RD_1RE1RG_0RF1RE_1LB0RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_0RA0LD_1LE1LG_0LF1LE_1RB0LF_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1342_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RE0LF_1LF1LD_1LG0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1342_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LE_1LG1RG_1LA0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1342_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LG_1LA0RC_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1342_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LG_0LF0LE_1RA0RA_1RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1342_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0RF_1LF0LG_1LG0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1342_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LD_1LF0LG_1LA0RD_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1342_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RC0LE_1LF0LG_1RA1LC_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
