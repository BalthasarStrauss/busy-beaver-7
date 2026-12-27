(* BEC7_418.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 418) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_418_00 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RE0LD_0LC1RF_1LE0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LE0RD_0RC1LF_1RE0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_418_01 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RB1RD_1LE1RD_0LC0LE_0RA0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_0LB1LD_1RE1LD_0RC0RE_0LA0RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_418_02 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LG1LD_1LE0RA_0RB1RE_---1RD_1RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RG1RD_1RE0LA_0LB1LE_---1LD_1LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_418_03 : ~halts (TM_from_str "1RB0RG_1LC1RG_1RA0LD_0RE0LD_1RF0LB_0LE0RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LG_1LA0RD_0LE0RD_1LF0RB_0RE0LD_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_418_04 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RC_0RE0LD_1RF0LB_1LE0RA_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LC_0LE0RD_1LF0RB_1RE0LA_0RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_418_05 : ~halts (TM_from_str "1RB0RG_1RC0LD_1RD0RG_1LB0LE_0LD0LF_0LB1RB_0RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_418_06 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0LF_0LD1LE_---1LF_1RC1RA_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0RF_0RD1RE_---1RF_1LC1LA_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_418_07 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1RB_0LE1LA_0RC1LF_1LE0LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD1LB_0RE1RA_0LC1RF_1RE0RF_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=010 *)
Lemma bec7_418_08 : ~halts (TM_from_str "1RB0RG_1RC1LC_1LD1RC_1RF1LE_1RG0LC_---0RA_0RF0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [0;1;0] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_418_09 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RB_0RA0LE_0LD1LE_0RC1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0LB_0LA0RE_0RD1RE_0LC1LF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=0001 *)
Lemma bec7_418_10 : ~halts (TM_from_str "1RB0RG_1RC1LF_1RD0RA_1LE1RA_1LB0LE_0LB0LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_1LD0LA_1RE1LA_1RB0RE_0RB0RE_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A E E (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_418_11 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD---_1LE0RD_0LE0LF_1RA1LA_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD---_1RE0LD_0RE0RF_1LA1RA_1LA0RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_418_12 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0RG_0RE---_1LF1RE_0LA0LF_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_0LD0LG_0LE---_1RF1LE_0RA0RF_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_418_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_0LF1RD_1RE0LA_0RC1LG_1LD1LE_---1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_418_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LE_1LF0LE_1LG1RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_418_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LE_1LF0LG_1LA1RD_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_418_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LG_0LF0LE_1RA0RA_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_418_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RC0LE_1LF0LE_1RA1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_418_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RD1LE_1LF0LE_1LG1RD_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_418_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_1LE0LF_1RA1LG_0LD0LA_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_418_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LE_1LF1LG_1LC1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_418_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1LA---_1LC0LG_0LB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_418_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1RA---_1LG0LG_1LC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_418_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1RA1LF_1LG0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_418_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0RC_1RA0LF_1LG1LE_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
