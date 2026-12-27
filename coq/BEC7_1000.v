(* BEC7_1000.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1000) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1000_00 : ~halts (TM_from_str "1RB0LE_1LC0RE_---1LD_1RB0LD_0RG1RF_1RG0RC_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_---1RD_1LB0RD_0LG1LF_1LG0LC_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1000_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1LD_1LE1LB_1LA0RG_0RB1RA_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1000_02 : ~halts (TM_from_str "1RB0LE_1LC1RA_---1LD_0LE1LC_1LF1LA_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1000_03 : ~halts (TM_from_str "1RB0LE_1LC1RA_0LD1LC_1RE---_0LF1LA_1RG0LF_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1000_04 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RD0LC_1LB1RE_1RF0RA_0RG---_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_0LD0RC_1RB1LE_1LF0LA_0LG---_0RG0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1000_05 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RD0LC_1LE1RF_1LB0RG_---1RE_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_0LD0RC_1RE1LF_1RB0LG_---1LE_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1000_06 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD1RA_1LA0LD_0LF1LA_1LG0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD1LA_1RA0RD_0RF1RA_1RG0RB_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1000_07 : ~halts (TM_from_str "1RB0LE_1RC0RC_0RD0LE_1LD0RC_0LF---_1RG1LF_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=0010 *)
Lemma bec7_1000_08 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD1RE_1LE---_1RA0RF_1LA0LG_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1LD1LE_1RE---_1LA0LF_1RA0RG_1RF0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A F F (@nil Sym) (@nil Sym) [0;0;1;0] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1000_09 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD---_1LE1LD_1LA1LF_1LA1RD_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1000_10 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1LG0LF_0RG1LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1000_11 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_0LE0LG_1LF1LA_0LA0LD_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1000_12 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_1LE0LA_0LF0LG_1LA0RE_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1000_13 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0RC_0RG0LE_---1LF_1LA0LF_0LA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1000_14 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0RC_0RG1RA_1LF1LA_0LA---_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1000_15 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RF_1LA0RC_0LA1LD_1RD1RB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1LF_1RA0LC_0RA1RD_1LD1LB_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1000_16 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LE0LD_1RA1LB_0RF---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1000_17 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_0LE1LB_1RA---_1LA1LF_0RB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F G B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1000_18 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RF0LD_0LE1LA_1LC1LE_---1RG_1LC0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_1000_19 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LD1LC_0RD1LA_1RB0RE_1LC0LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1000_20 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RC_1RE1LA_1RC1LE_1LD0LG_1RG1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1000_21 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RC_1RE1LA_1RC1LE_1RE0LG_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1000_22 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1LA_1LE---_0LA1LC_0LG1RF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1000_23 : ~halts (TM_from_str "1RB0LF_0RC0RB_1RD0RA_1LE1RD_0LF0LE_1LG1LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LB_1LD0LA_1RE1LD_0RF0RE_1RG1RD_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1000_24 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RE_0RE0RG_1RC0LB_0LA1RC_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LE_0LE0LG_1LC0RB_0RA1LC_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F A [0] [0] [0;1] [0;1] 5000%N. Qed.
