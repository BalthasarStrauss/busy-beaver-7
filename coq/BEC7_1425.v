(* BEC7_1425.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1425) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1425_00 : ~halts (TM_from_str "1RB0LA_1LC0RG_1LE0LD_0LC0LE_1RE0RF_1LA1RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LG_1RE0RD_0RC0RE_1LE0LF_1RA1LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1425_01 : ~halts (TM_from_str "1RB0LA_1RC1LE_1RD0RC_0LB0RG_1RE1RF_0LA1LF_---1RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1425_02 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LD1RC_0LE1LA_1RF0LE_0RF0RG_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1425_03 : ~halts (TM_from_str "1RB0LB_0LC1RG_1LD1LB_1RE1LD_0RF0RE_0LA1RE_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1425_04 : ~halts (TM_from_str "1RB0LB_0RC1RC_1RD1LG_0LE0RD_0LA1LF_1LB---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1425_05 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LE1LD_0RB1LC_1RA1LF_---1LG_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1425_06 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LF1LD_0RE---_1LA1RE_1RG0LF_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1425_07 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0RG_---1LA_1LB1LF_1LE1RB_0RC0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat E G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1425_08 : ~halts (TM_from_str "1RB0LB_1RC0LF_1RD1LC_0LE0RD_1RC1LA_0LG1LB_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1425_09 : ~halts (TM_from_str "1RB0LB_1RC0RC_1LD---_1LG1RE_1RD1RF_0RE0RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LC_1RD---_1RG1LE_1LD1LF_0LE0LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E G A [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1425_10 : ~halts (TM_from_str "1RB0LB_1RC0RE_0RD0RC_1RE0RG_1LF1RE_0LA0LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LE_0LD0LC_1LE0LG_1RF1LE_0RA0RF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1425_11 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0LE_---1LC_1RF1LE_1RG0RF_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1425_12 : ~halts (TM_from_str "1RB0LB_1RC1RF_0RD0RC_1LD0LE_1LB1LF_0RA1LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1425_13 : ~halts (TM_from_str "1RB0LB_1RC1RG_1RD0RC_0RE1RE_0LF1LG_1LD---_0LA1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1425_14 : ~halts (TM_from_str "1RB0LC_0LA1RE_0LD1LF_1LA1LD_1LA0RE_1LD0LG_---1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1425_15 : ~halts (TM_from_str "1RB0LC_0LC1LD_0LA1LD_1LA0RE_1RD1RF_1RD1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RD_0RA1RD_1RA0LE_1LD1LF_1LD1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1425_16 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LB_1RA0LC_1RB1RF_1RB1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD1RB_1LA0RC_1LB1LF_1LB1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1425_17 : ~halts (TM_from_str "1RB0LC_1LC---_1LE0LD_0LB1LC_1RF1LA_1RG1LF_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1425_18 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RD1LB_0LE0RD_1RA1LF_0LG0LC_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1425_19 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF1LD_0RE0LG_0RB1LA_0LA---_1LD1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1425_20 : ~halts (TM_from_str "1RB0LC_1LC1LG_1RD0LB_1RF1LE_1LD0LD_0RA0RF_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1010 *)
Lemma bec7_1425_21 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD1LC_1LF1LB_1RD1RE_1LA1LG_---0LA") c0.
Proof. solve_becpos7_vm 1000%N 0%nat D E (@nil Sym) (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;1;1] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1425_22 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0RA_1LE1RD_0LF0LE_1RG1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD0LA_1RE1LD_0RF0RE_1LG1LD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1425_23 : ~halts (TM_from_str "1RB0LC_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LE0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1425_24 : ~halts (TM_from_str "1RB0LD_0LC1RC_1LA0RC_0LF1LE_1LF1LG_1LA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
