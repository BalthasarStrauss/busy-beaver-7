(* BEC7_912.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 912) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=0001 *)
Lemma bec7_912_00 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LD0LC_1LA0LA_1RG1RF_0RA---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RD0RC_1RA0RA_1LG1LF_0LA---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_912_01 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RC_0RF1LE_1RF0LA_0LA1LF_0LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_912_02 : ~halts (TM_from_str "1RB0LG_1RC0RD_0RD0RC_1LD0LE_1LF1LA_1RC1LE_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_912_03 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF0RD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_912_04 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RE1LE_0LF1LE_0RB0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_912_05 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE0LC_---1LF_0LA0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_912_06 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE0LC_1LA1LF_0LA1RA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_912_07 : ~halts (TM_from_str "1RB0LG_1RC1LC_1RD1LF_1LE0RD_0LB1LE_1LE0LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_912_08 : ~halts (TM_from_str "1RB0LG_1RC1RE_1RD0LA_1LE0RC_---1RF_0RD1LA_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1LD0RA_1RE0LC_---1LF_0LD1RA_0RA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C G A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_912_09 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RG_1LE0LD_1LF0LD_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_912_10 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1LE0LG_1RF0LG_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_912_11 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1LE0LG_1RF0RB_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_912_12 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_1LF0RD_0LG0LB_---0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_912_13 : ~halts (TM_from_str "1RB0RA_0LC0LG_0RD1LD_0LE0LB_1LF1RB_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_912_14 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LD1LB_0RD1LE_1RF---_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=11 *)
Lemma bec7_912_15 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1RE---_1LF1LE_1RG0LF_0LE1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_912_16 : ~halts (TM_from_str "1RB0RA_0LC0RA_0RC1LD_0LE---_1LF0LE_1RG0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_912_17 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF1LD_0LE1LC_1RC---_1RG0LF_0LD1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_912_18 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LF0LD_1RE0LC_1RC---_1LG1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_912_19 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RB_0LF0RE_0LG---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_912_20 : ~halts (TM_from_str "1RB0RA_0LC1LF_0LE1LD_0LC0LE_1RA0LG_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_912_21 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LE0LD_1LB1LD_1RA1LC_---0RG_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat C A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_912_22 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LF1LD_0LE0LF_0RB---_1RA0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_912_23 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_0LA0LF_0RE0LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_912_24 : ~halts (TM_from_str "1RB0RA_0LC1RA_1RG1LD_1RE0LF_1LC1LF_---0LE_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.
