(* BEC7_999.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 999) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_999_00 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD1RC_1LE1LG_0LA1LF_1LE---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_999_01 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LC0LD_1LE1LF_1RB1LD_1LG0RF_1RA---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_999_02 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0LD_1RE1LG_1LA1LE_1LA0RF_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_999_03 : ~halts (TM_from_str "1RB0LC_1LA0LE_0LD1LC_1RA1LG_1RF1LE_0RA0RF_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_999_04 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LD1LC_0LE0LG_1RF0LE_0RF0RB_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_999_05 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_1LE1RG_1RB1RF_0RD0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_1RE1LG_1LB1LF_0LD0LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_999_06 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LA1LD_1LA1LF_0RB0RF_0LG0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RA1RD_1RA1RF_0LB0LF_0RG0LD_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_999_07 : ~halts (TM_from_str "1RB0LC_1RC0RF_1RD0RA_1LE1RD_1LB0LE_0RG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1LD0LA_1RE1LD_1RB0RE_0LG0RC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_999_08 : ~halts (TM_from_str "1RB0LC_1RC0RF_1RD0RA_1LE1RD_1LB0LE_0RG0LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1LD0LA_1RE1LD_1RB0RE_0LG0RC_1LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_999_09 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD1LE_1LB0LF_---1LC_1RG1LF_1RD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_999_10 : ~halts (TM_from_str "1RB0LD_0RC1RF_0RD---_1LE0RD_0LE1LF_1RG0RA_0RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_0LD---_1RE0LD_0RE1RF_1LG0LA_0LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_999_11 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LD1LC_1RA1LE_0LG1LF_1LC0RC_1RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_999_12 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RE1LD_1LC0LD_1RB1RE_0RA1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LE1RD_1RC0RD_1LB1LE_0LA1LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_999_13 : ~halts (TM_from_str "1RB0LD_1LC1RA_1RD1LC_1LE1LA_0LF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=0 d1=01 *)
Lemma bec7_999_14 : ~halts (TM_from_str "1RB0LD_1RC1LD_0LD1RE_0LA1LD_---0RF_1LA0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RD_0RD1LE_0RA1RD_---0LF_1RA0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat G D A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_999_15 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_0LF1RF_1RG1RB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_0RF1LF_1LG1LB_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_999_16 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LF1LC_1LF1RA_---1RG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RF1RC_1RF1LA_---1LG_0RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_999_17 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RE1LD_0RB1LA_1RF0LG_1RB0RF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_999_18 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RE1LD_1RA1LA_1RF0LF_1LB0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_999_19 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RA_1RE0LF_1RG1RC_0RD1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LA_1LE0RF_1LG1LC_0LD1RG_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_999_20 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RE_1LB1RD_0RG0RF_1RD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RB_1RD1LE_1RB1LD_0LG0LF_1LD0LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_999_21 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RC_0LD0LE_0RF1LA_1RG---_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD0LC_0RD0RE_0LF1RA_1LG---_1LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_999_22 : ~halts (TM_from_str "1RB0LE_1LB1LC_1RD0LC_0RD0RA_1LF---_0LG1LE_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_999_23 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LC_1RA0LE_1LF0RE_1LG---_0RG0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_999_24 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LF1LD_0RB1RA_1LA0RF_0LG---_1LE0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
