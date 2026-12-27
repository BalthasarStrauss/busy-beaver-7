(* BEC7_1854.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1854) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1854_00 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA1LD_0LE1LB_0RB0LF_1LA---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1854_01 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RE1RD_1LC1LD_---1RB_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1854_02 : ~halts (TM_from_str "1RB0LG_0LC1LC_0LF1LD_1RE1LD_0RC0RE_1LC0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1854_03 : ~halts (TM_from_str "1RB0LG_0LC1LF_1LF0RD_1RE1LD_0RB0RE_0LA1RD_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1854_04 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RB_1LE1RD_0RF0LE_1LE1RG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LB_1RE1LD_0LF0RE_1RE1LG_0RA1LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1854_05 : ~halts (TM_from_str "1RB0LG_0RC0RE_1RD0RC_1LE1RC_---1RF_0RD1LA_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LE_1LD0LC_1RE1LC_---1LF_0LD1RA_1RF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C G G [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1854_06 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RD1LA_1RE0RD_1RF1RD_0LC---_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_1LD1RA_1LE0LD_1LF1LD_0RC---_1RC0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1854_07 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1LA_1RF0RE_1LA1RF_1RE0RF_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_---1RA_1LF0LE_1RA1LF_1LE0LF_1RC0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1854_08 : ~halts (TM_from_str "1RB0LG_1RC---_0LC0LD_1LG1RE_0RF1RF_1LC0RE_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0RC0RD_1RG1LE_0LF1LF_1RC0LE_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1854_09 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RB1LE_---0LF_1LD0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1854_10 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RE1LE_1RC0LF_1LA0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1854_11 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1LF_1LF1LA_0LA0LD_---1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_1854_12 : ~halts (TM_from_str "1RB0LG_1RC1RC_1RD0RC_0LE0LC_1LF1LE_0LA---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C D [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1854_13 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1LE0LG_1RF0LD_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1854_14 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LE1LD_0LC0LD_1LF---_1RA1LF_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1854_15 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD0RB_1RE0LC_1LF1RA_---1LG_1LD1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1854_16 : ~halts (TM_from_str "1RB0RA_0LC0RD_1LD1LB_1LE1RB_1LF---_1RG0RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1854_17 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1LF_0LF1RA_0LG---_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1854_18 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1RE1LB_0LF1LE_0LG---_1RA1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1854_19 : ~halts (TM_from_str "1RB0RA_0LC1LG_1LE1LD_0LC0LB_1RF1RA_1RA1LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1854_20 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RG1LD_0LE---_0LF0LB_1RC1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1854_21 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LB0LG_1LF---_1RA1LG_1LF0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1854_22 : ~halts (TM_from_str "1RB0RA_0LC1RC_1RB1LD_1RE0LF_1LG1LF_---0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1854_23 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LG1LD_1RC0LE_1LF0LC_1RA1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1854_24 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD0LB_1LE0LD_1RF1LC_1RA1LF_---1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
