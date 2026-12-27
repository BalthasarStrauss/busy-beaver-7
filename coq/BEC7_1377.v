(* BEC7_1377.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1377) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1377_00 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RD_0RG1LE_---0LF_1LD0LE_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD0LD_0LG1RE_---0RF_1RD0RE_1RA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1377_01 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD0LE_1RF1LC_1LC0LA_0RG0RA_---0RC") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1377_02 : ~halts (TM_from_str "1RB0RB_0LB1RC_1LD0RC_0LE1LD_0RF0LG_1LA---_0LF0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1377_03 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LD1LC_1RA1LE_0RF0LA_0LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1377_04 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE1RD_0RB1RD_0RB0LE_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LF_1RE1LD_0LB1LD_0LB0RE_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1377_05 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LD0LF_0LE1LD_1RA0LD_1RA1LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1377_06 : ~halts (TM_from_str "1RB0RC_0RC1RE_1LD0LF_1RE1LD_1LA0RE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1377_07 : ~halts (TM_from_str "1RB0RC_1LB0RA_1RD0LC_0RE1RD_1LF1RG_1LC1LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0LA_1LD0RC_0LE1LD_1RF1LG_1RC1RA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1377_08 : ~halts (TM_from_str "1RB0RC_1LC---_1LD1RA_1LE1RG_1LF1RE_0RD0LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1RD1LA_1RE1LG_1RF1LE_0LD0RF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1377_09 : ~halts (TM_from_str "1RB0RC_1RC---_0LD0RA_0LG0LE_1LG1LF_0LE0RD_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1377_10 : ~halts (TM_from_str "1RB0RC_1RC1LG_0LD0RA_0LF1LE_---1LC_1LB0LF_1LB1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1377_11 : ~halts (TM_from_str "1RB0RD_0RC0LB_0LD1RE_1LB1RG_1RF---_1LA0RB_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RB_0RD1LE_1RB1LG_1LF---_1RA0LB_1LD1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1377_12 : ~halts (TM_from_str "1RB0RD_1LC0LB_0RA1LD_1LE1LG_1RF0RE_1LB1RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_0LA1RD_1RE1RG_1LF0LE_1RB1LE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1377_13 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD1RC_0LE0LD_0RF0LC_0RG---_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RD1LC_0RE0RD_0LF0RC_0LG---_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1377_14 : ~halts (TM_from_str "1RB0RD_1LC0RB_0LC0LD_1RE0LG_1RF---_1RG1RD_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LB_0RC0RD_1LE0RG_1LF---_1LG1LD_0LB0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_1377_15 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RA0LB_1RE1RG_1RC1LF_0LG0RA_---0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1377_16 : ~halts (TM_from_str "1RB0RD_1RC---_0LA0RD_1LE1RF_0LF0LG_1RD1LC_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_0RA0LD_1RE1LF_0RF0RG_1LD1RC_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1377_17 : ~halts (TM_from_str "1RB0RD_1RC0LB_0LA0RC_1LE1LA_1LF---_1LG1LA_1RC1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1377_18 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD0RG_0LD0LE_1LC1LA_1RG---_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LF_1RD0LG_0RD0RE_1RC1RA_1LG---_0LC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1377_19 : ~halts (TM_from_str "1RB0RE_0RC---_0LD0LC_1LE0RF_0RG0RF_1LC1RF_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_0RD0RC_1RE0LF_0LG0LF_1RC1LF_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1377_20 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RC_0LA1RG_1LF1RE_0LA0LF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA1LC_0RA1LG_1RF1LE_0RA0RF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1377_21 : ~halts (TM_from_str "1RB0RE_1LC---_0LE1LD_1RE1RF_1RA0RC_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RE1RD_1LE1LF_1LA0LC_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1377_22 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LD0LC_1RA0RF_1RD---_0RE0LA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_1RD0RC_1LA0LF_1LD---_0LE0RA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1377_23 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RG0RF_1RE1RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LG0LF_1LE1LE_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1377_24 : ~halts (TM_from_str "1RB0RE_1RC1LA_0RD0RG_1LA---_1LF1RE_0LA0LF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RA_0LD0LG_1RA---_1RF1LE_0RA0RF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
