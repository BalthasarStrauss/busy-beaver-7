(* BEC7_391.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 391) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_391_00 : ~halts (TM_from_str "1RB0LC_1LC1LA_1LF0LD_0RD0RE_1LB1RG_1RD0LF_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_391_01 : ~halts (TM_from_str "1RB0LC_1LC1RD_0RF0RB_0LD1RE_0RB---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_0LF0LB_0RD1LE_0LB---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_391_02 : ~halts (TM_from_str "1RB0LD_0LC1RC_1LA0RC_0LF1LE_1RF0LG_1LA1LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_391_03 : ~halts (TM_from_str "1RB0LD_0LC1RF_---0RD_0LE1LG_1LA1LC_1LA0RF_1LE0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_391_04 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LA1RC_0LE1LD_1LF---_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_391_05 : ~halts (TM_from_str "1RB0LD_1LC0RC_0LD1RC_1RG0RE_1LF1RE_1LD0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_0RD1LC_1LG0LE_1RF1LE_1RD0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_391_06 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LD1LC_1LE0LG_1RF0LE_0RF0RA_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_391_07 : ~halts (TM_from_str "1RB0LD_1LC1RC_1LA0RC_0LF1LE_1RF1LG_1LA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_391_08 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RB_1LE0LA_1RF1LD_0RG1RE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LB_1RE0RA_1LF1RD_0LG1LE_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_391_09 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD0RC_0LG1LE_1LA1LF_0LA0RC_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_391_10 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD---_1LE0RD_0LB1LE_1LG0RB_1LE0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_391_11 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1RC1RF_1RG1LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1LC1LF_1LG1RC_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_391_12 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LC0LF_1LG1LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_391_13 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LD0LF_0LG1LE_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_391_14 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1LB1LB_1LA0RG_0RB1RA_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_391_15 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RF1LD_1LE1LA_1RC0LG_1RG---_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_391_16 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RE1LD_0LC1LA_1RF0LF_1LB0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_391_17 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA0RC_0RB0LG_0LF1LB_---1LE_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_391_18 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1RE0LB_1LF0RD_0RC0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1LE0RB_1RF0LD_0LC0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_391_19 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD0RC_0LB0RD_1LG0LF_1LE---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_391_20 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RC_0LA0LD_1RF1LA_1RG---_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD1LC_0RA0RD_1LF1RA_1LG---_0RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_391_21 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RB_1LE1RC_0RF0LE_0LD1RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0LB_1RE1LC_0LF0RE_0RD1LA_1RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_391_22 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RE0LD_0LC0LA_0RF1RG_1RA1LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LE0RD_0RC0RA_0LF1LG_1LA1RA_1LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_391_23 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RE0LD_1LB0LD_0RA0RF_0RG1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_1LE0RD_1RB0RD_0LA0LF_0LG1LC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_391_24 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD1RC_1LA0RC_0LF1LD_---1RG_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD1LC_1RA0LC_0RF1RD_---1LG_0RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
