(* BEC7_869.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 869) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_869_00 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LG1RD_0RG1LE_---1LF_0LB0RD_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_869_01 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RD0LD_1LB1LE_1LF---_1RA1LF_0LB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_869_02 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF0RD_1LE1LD_0LF---_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_869_03 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF0LD_1RE---_1LE0LB_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_869_04 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC0LG_1LB1RF_1LE1RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC0RG_1RB1LF_1RE1LC_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_869_05 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC0RF_1LB1RC_1RG0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC0LF_1RB1LC_1LG0LA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_869_06 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF0LD_1LE---_1LC0LF_0LE1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_869_07 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LG1LD_1LE---_0LF---_1RA1LF_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_869_08 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF1LD_1RD1LE_1LB0LE_1RA1LF_---1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_869_09 : ~halts (TM_from_str "1RB0RA_1LC1LG_1LE0LD_1LB0LB_1LF---_1RA1LF_1RC0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_869_10 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB1RD_1LG0LE_1LC1LF_1LE0LD_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_869_11 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD0LC_0RE1LC_1LG1RF_0RG---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD0RC_0LE1RC_1RG1LF_0LG---_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=01 *)
Lemma bec7_869_12 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD1LB_1RC1LE_1LD0LF_1LE0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E A B [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_869_13 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RG1LD_0LE0LB_1LF0LD_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=001 *)
Lemma bec7_869_14 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LB_1RA1LF_0RB0LB_0LE0LG_1RC---") c0.
Proof. solve_bec7_vm 1000%N 2%nat F A A (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_869_15 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB0LG_0RE1LD_0RC0LF_1LE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_869_16 : ~halts (TM_from_str "1RB0RA_1RC0LG_1RD1RF_1LE1RD_1LB0LE_0RA---_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RG_1LD1LF_1RE1LD_1RB0RE_0LA---_0RB1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_869_17 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD0RE_1RA1LC_1RF0LF_1LG---_0LE0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=011 *)
Lemma bec7_869_18 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD0LD_1LE0LC_0LF1LC_1RF0RG_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_869_19 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD0LC_1RE0RG_0RF---_0RG0RA_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD0RC_1LE0LG_0LF---_0LG0LA_1RB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_869_20 : ~halts (TM_from_str "1RB0RB_1RC1RB_0RD0RE_1LE0RD_0LE0LF_1RG1LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LB_0LD0LE_1RE0LD_0RE0RF_1LG1RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_869_21 : ~halts (TM_from_str "1RB0RC_0LA0RA_1RD1LG_1LE---_1LF1RE_0LG0LF_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LA_1LD1RG_1RE---_1RF1LE_0RG0RF_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_869_22 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD1LF_0LE1LD_1RA1LC_1RD0LG_---0LC") c0.
Proof. solve_bec7_vm 1000%N 4%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_869_23 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RD1LC_1RE0RD_1LF1LA_1LC0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_869_24 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RE1RF_0LA1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LE1LF_0RA1LG_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
