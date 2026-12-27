(* BEC7_892.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 892) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_892_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RD0LC_1RE1RG_1LG1RF_1RG---_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LD0RC_1LE1LG_1RG1LF_1LG---_1LA0RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_892_01 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LA1LD_0LE1LG_1LF0LE_1LC1LE_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_892_02 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD1LC_1RG1LE_---0LF_1LD0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_892_03 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RF1LD_1RC0LE_1LC0LD_---1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_892_04 : ~halts (TM_from_str "1RB0RA_1LC1RB_1RF0LD_0LE1LD_1RC---_1LD0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_892_05 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE0LD_1LE1LF_1RF1LC_0LG0RA_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_892_06 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1LC_1RE0LE_1RA1LF_1LG0LB_1RG0LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_892_07 : ~halts (TM_from_str "1RB0RA_1RC0LE_0LC1LD_1LF0LE_0LB0RG_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_892_08 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD1LG_1LE---_0LA0LF_1LD1LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_892_09 : ~halts (TM_from_str "1RB0RA_1RC0LF_1RD1RE_1LE1RD_0RF0LE_0LD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RF_1LD1LE_1RE1LD_0LF0RE_0RD1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_892_10 : ~halts (TM_from_str "1RB0RA_1RC0LG_1LD1RB_1RF0LE_---0LC_1RA1LF_0RC1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_892_11 : ~halts (TM_from_str "1RB0RA_1RC0RG_1RD0LD_1LE1LC_1LF1RC_1RA1LE_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_892_12 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_1LG0LE_0RC1LF_1RB---_1LB0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_892_13 : ~halts (TM_from_str "1RB0RA_1RC1RB_1RD---_1RE1RB_1LF1RA_0RD1LG_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LB_1LD---_1LE1LB_1RF1LA_0LD1RG_1RF0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B G G (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_892_14 : ~halts (TM_from_str "1RB0RB_0LC1LE_1RD0LB_1RE1RF_1LC0RD_0LA1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RE_1LD0RB_1LE1LF_1RC0LD_0RA1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_892_15 : ~halts (TM_from_str "1RB0RB_0RC1RB_1RD0RG_1LE1RD_0LF0LE_1RA1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1LD0LG_1RE1LD_0RF0RE_1LA1RF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_892_16 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RE1LC_0RG0RF_1RE0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1LE1RC_0LG0LF_1LE0LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_892_17 : ~halts (TM_from_str "1RB0RB_1LC1RD_1RC1LB_---0LE_0LF1LE_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_892_18 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RG_0RF1LE_0LG0LC_---1RB_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD1LG_0LF1RE_0RG0RC_---1LB_0RE1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_892_19 : ~halts (TM_from_str "1RB0RB_1RC0RF_1LD1RB_0RF0LE_1LD0LD_1RC1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LF_1RD1LB_0LF0RE_1RD0RD_1LC1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_892_20 : ~halts (TM_from_str "1RB0RB_1RC1LB_0LD0RC_0RB1LE_0LF1RA_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_892_21 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1RG_1LE0LD_1LF1LD_1LA0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD1LG_1RE0RD_1RF1RD_1RA0LB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_892_22 : ~halts (TM_from_str "1RB0RC_0LC0RF_1LD1RC_1RG1RE_1LF0RE_0LF0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LF_1RD1LC_1LG1LE_1RF0LE_0RF0RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_892_23 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RF0RC_---1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LF0LC_---1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_892_24 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF1RG_0LA1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF1LG_0RA1LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
