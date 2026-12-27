(* BEC7_189.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 189) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_189_00 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1RC_1LE0RC_1LG1LF_1LA0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD1LC_1RE0LC_1RG1RF_1RA0RA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_189_01 : ~halts (TM_from_str "1RB0LF_0RC1RC_1RD0RB_1LE1LD_1LA1LF_1RD0RG_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_189_02 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RE_1LE0RG_1RC1RE_0LA1LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LE_1RE0LG_1LC1LE_0RA1RF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_189_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD1LC_0LE0RD_1RC1LA_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_189_04 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD1LB_1RE0RC_0LA1LB_1LB1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=11 *)
Lemma bec7_189_05 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD1LD_1RE0RC_0LA1LB_0RG1LG_1LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E C D [0] [0] [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_189_06 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD0RE_1LB0RE_1RD0LA_0LA1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RF_0LD0LE_1RB0LE_1LD0RA_0RA1RG_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_189_07 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1RB0LA_1LG1LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_189_08 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1RE_1LA0LE_---1LG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_189_09 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE1LG_1RF---_0LD1LA_0LA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_189_10 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0LB_1LA1LE_---0RF_0LD1LC_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_189_11 : ~halts (TM_from_str "1RB0LG_0LC1LC_0LA1LD_1RE1LD_1RF0RE_0LB0RE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_189_12 : ~halts (TM_from_str "1RB0LG_0LC1LD_0LF1LD_1RE1LD_0RC0RE_1LC0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_189_13 : ~halts (TM_from_str "1RB0LG_1LB0RC_0RB1LD_1LE0LA_1RF---_1LC1RF_1LA1RG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_189_14 : ~halts (TM_from_str "1RB0LG_1LC0RF_---0LD_0LE1LD_1RA0LF_0RB1RE_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_189_15 : ~halts (TM_from_str "1RB0LG_1LC1LA_1LD1LB_0RE0LE_1RG1RF_1LD0RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_189_16 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LA0LD_1LE1LD_1RF0LE_0RF0RB_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_189_17 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RE_1LA0LC_0RF0RE_1RD1LB_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LE_1RA0RC_0LF0LE_1LD1RB_0RA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F G A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_189_18 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LD0RG_1LB1LE_0RA1LF_0LB---_0RC0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_189_19 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE0RC_---1LF_0LA0LE_0LB1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_189_20 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1LE0LG_1RF0LD_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_189_21 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LE1LD_0LC0LG_1RF0RF_1RA1LF_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_189_22 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1LB_0LF1RC_0LG---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_189_23 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RB_0LF---_0LG---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_189_24 : ~halts (TM_from_str "1RB0RA_0LC1LD_1RC1LA_---0LE_1RF0LG_1RA1LF_0LB1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
