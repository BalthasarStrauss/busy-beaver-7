(* BEC7_2036.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2036) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2036_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_0LG1LC_0LA0LF_1RF0RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_0RG1RC_0RA0RF_1LF0LE_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2036_01 : ~halts (TM_from_str "1RB0LD_1RC1LB_0RD0RC_0LE1LB_1LF1LC_0LA1LG_---1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2036_02 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LD0RC_0RE1LE_1LA0LF_0LG---_0RA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2036_03 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RG_---1LC_1LB1RF_1LB0LF_1RB0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2036_04 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LC0LF_1LG1LE_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2036_05 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1LB0RA_1LA0RG_0RB1RA_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2036_06 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD1RB_1LE---_1LF1RE_1LG0LF_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD1LB_1RE---_1RF1LE_1RG0RF_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2036_07 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RC_0LA0LD_0RF1LA_1RG---_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD1LC_0RA0RD_0LF1RA_1LG---_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D A [0] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_2036_08 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0LE1LF_1LA0LD_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2036_09 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LC0LD_1RE1LD_1RF1RG_---1RA_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LB_0RC0RD_1LE1RD_1LF1LG_---1LA_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2036_10 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RE0LD_0RB1RA_1LA1LF_1LA1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2036_11 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RC1LD_1RE1LG_1LA1LE_0RB1RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2036_12 : ~halts (TM_from_str "1RB0LE_1LC1RA_---1LD_1RE1LC_0LF1LA_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2036_13 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD1RC_1LA0RC_0LF1LD_---0LE_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD1LC_1RA0LC_0RF1RD_---0RE_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2036_14 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD1RC_1LA0RC_0LF1LD_1RB0LE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD1LC_1RA0LC_0RF1RD_1LB0RE_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_2036_15 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RG_1LE0LE_0RF0LD_0LC1LB_0RC0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat D G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2036_16 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD1RC_---1RA_1RD0RF_1LG1RF_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LC_1RD1LC_---1LA_1LD0LF_1RG1LF_1RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2036_17 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1LF0LG_1LD0RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_2036_18 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LC0RD_0RG0LE_1LA0LA_0RF1RB_---1LF") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F F (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2036_19 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1RC_1LA0RC_0LA1LD_0LG0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1LC_1RA0LC_0RA1RD_0RG0LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2036_20 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RF_1LA0RC_0LA1LD_0LG---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0LF_1RA0LC_0RA1RD_0RG---_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_2036_21 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF1LD_1RE1LD_0RB0RE_1LA---_0LA1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2036_22 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA1LD_0LE0RD_0RB---_0LG1RF_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2036_23 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LC_1RA1LE_1RG0RA_0LE---_1RB0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2036_24 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LG1LD_1RE1LB_0RB1RA_1LA1LF_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
