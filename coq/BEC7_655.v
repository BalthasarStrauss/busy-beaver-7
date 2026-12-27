(* BEC7_655.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 655) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_655_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RE_0LG1LC_0LA1RF_0LC---_0RE1LD") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_655_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD---_0LE1LA_1LF0LE_1RA1LG_1RF1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_655_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1RE1LE_0LF0LB_0RC1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_655_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA1RE_0LC1LE_0LG0RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_655_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1LF1LE_0LG0LC_1RA---_1LD0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_655_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RB_1LA0LE_1LF0RF_1LD0LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_655_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LE1LB_1LE0LF_1LA1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_655_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LA_0LA0LE_0LF1LC_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_655_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD1RB_1RE0LG_1RF0LC_1LD---_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_655_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD1RG_1LE0LF_---0LF_1LA1LD_1RC1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_655_10 : ~halts (TM_from_str "1RB1LA_1RC0RC_0RD1RC_1RE0RG_1LF1RE_0LA0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LC_0LD1LC_1LE0LG_1RF1LE_0RA0RF_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_655_11 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD---_1RE1RD_1LF0RG_0LF0LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1LD---_1LE1LD_1RF0LG_0RF0RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_655_12 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD---_1RF1RE_0RC1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD---_1LF1LE_0LC1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_655_13 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD---_0RE1RD_1LF1RE_0LA0LF_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD---_0LE1LD_1RF1LE_0RA0RF_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_655_14 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD1RF_1LE---_0RF1RE_1LG0RE_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1LD1LF_1RE---_0LF1LE_1RG0LE_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_655_15 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0RG_1LE0RD_0LE0LA_---0RC_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_1LD0LG_1RE0LD_0RE0RA_---0LC_1LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_655_16 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD0RC_1LE0RA_0LA1LE_0LB1LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_655_17 : ~halts (TM_from_str "1RB1LB_1RC0RE_1LD1RB_1LE0LD_1RA1RF_1RG1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LE_1RD1LB_1RE0RD_1LA1LF_1LG1RD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_655_18 : ~halts (TM_from_str "1RB1LB_1RC1LB_0LD0RC_1RB1RE_1LF0LE_1RA0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_655_19 : ~halts (TM_from_str "1RB1LB_1RC1LD_0LA0RC_0LE---_1LF0LG_1LG1RE_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_655_20 : ~halts (TM_from_str "1RB1LB_1RC1RG_1LD0RB_1LF0LE_0LD1LC_1RE---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LG_1RD0LB_1RF0RE_0RD1RC_1LE---_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_655_21 : ~halts (TM_from_str "1RB1LC_0LA1LG_0LD0RC_1RE1LF_1RC1LE_---0LG_1LE0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_655_22 : ~halts (TM_from_str "1RB1LC_0LA1RF_0LD0LC_1LE0LG_1RF1LE_0RB0RF_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_655_23 : ~halts (TM_from_str "1RB1LC_0LB1LA_1RD1RG_1RF1RE_---0RC_1LB1RD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB1RA_1LD1LG_1LF1LE_---0LC_1RB1LD_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_655_24 : ~halts (TM_from_str "1RB1LC_0LC---_1LD1RC_1RG1RE_1LF0RE_0LF0LD_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RD1LC_1LG1LE_1RF0LE_0RF0RD_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.
