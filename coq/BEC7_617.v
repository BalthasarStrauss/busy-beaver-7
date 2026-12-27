(* BEC7_617.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 617) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_617_00 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RE0LD_0LC1LB_1RA0RF_0RA1RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LE0RD_0RC1RB_1LA0LF_0LA1LC_0RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_617_01 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RF1LD_0LE---_1LB0LE_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_617_02 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB0LE_1RB1RF_1LA---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_617_03 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LD1LE_0LA0LF_0RE0LB_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_617_04 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RF_0LE1LG_1RA1LD_1RA1LF_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_617_05 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF1LD_0LE1LF_1LC0LG_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_617_06 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RD1LB_0LE0LD_1RA1LD_---1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_617_07 : ~halts (TM_from_str "1RB0RA_0LC1LG_1LD0RB_0LE0LF_0LF---_1RA0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_617_08 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_0RE1LF_---1LA_0RF0LG_1LC0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_617_09 : ~halts (TM_from_str "1RB0RA_0LC1RC_0LG1LD_0LE0LF_0LF---_1RA0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_617_10 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_1RG1RC_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_617_11 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD1LC_1LE0RG_1LG0LF_0LB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_617_12 : ~halts (TM_from_str "1RB0RA_0RC0RE_0LD0LG_1LE1LF_---0LF_1RC1LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_617_13 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0LB_1LE0LC_1LF1LC_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_617_14 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD---_1LE1RE_1LA1LF_1RD1LG_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_617_15 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB1LG_1LF---_1RA1LF_0RG0RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_617_16 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE0LD_1LE0LG_0RB1LE_1RA1LF_1RE---") c0.
Proof. solve_bec7_vm 1000%N 2%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_617_17 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF1LD_0LE---_1LC1RG_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_617_18 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF1LD_0LE1LF_0RB1LE_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_617_19 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC0RG_1LB1RF_1RD1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC0LG_1RB1LF_1LD1LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_617_20 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LF0LD_1LE1LB_1RA0LB_1RE1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_0RF0RD_1RE1RB_1LA0RB_1LE1RG_0RB---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A D (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_617_21 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RG1LD_1LE---_0LF0LE_1LG0RC_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_617_22 : ~halts (TM_from_str "1RB0RA_1LC0RF_---1LD_1RE0LE_1RF1LE_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_617_23 : ~halts (TM_from_str "1RB0RA_1LC1LA_---0LD_1RE0RD_1LF1RD_0LG0LF_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RA_---0RD_1LE0LD_1RF1LD_0RG0RF_1LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F G [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_617_24 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RD0LC_1RE0RG_1LF1RF_0RD0LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LD0RC_1LE0LG_1RF1LF_0LD0RB_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
