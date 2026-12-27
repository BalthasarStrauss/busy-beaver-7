(* BEC7_014.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 14) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_014_00 : ~halts (TM_from_str "1RB1RA_1LC1LB_0LE0LD_1LB0LB_1RF0LG_0RF0RA_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_014_01 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RD1LB_1RA0RD_1LG1LF_---0LE_0LD0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_014_02 : ~halts (TM_from_str "1RB1RA_1RC1LF_1LD---_0RA1LE_1LD0LE_1LE1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RF_1RD---_0LA1RE_1RD0RE_1RE1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_014_03 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD---_1RE1RB_1LF1RE_0LG0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LC_0LD---_1LE1LB_1RF1LE_0RG0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_014_04 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD---_1LE0RD_0LE0LF_1RA1RD_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LG_1LD---_1RE0LD_0RE0RF_1LA1LD_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_014_05 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RC_---1RG_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LC_---1LG_0RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_014_06 : ~halts (TM_from_str "1RB1RC_1LC0LE_1RA1LD_0RD0LB_0LG1RF_1RD0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_014_07 : ~halts (TM_from_str "1RB1RC_1LC0LE_1RA1LD_0RD0LB_1RG1RF_1RD0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_014_08 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LD1RC_0RB0LD_1LC0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LE_1RD1LC_0LB0RD_1RC0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_014_09 : ~halts (TM_from_str "1RB1RC_1RC0RE_1LD0LC_0RA1RB_1LF0RG_1LC1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LE_1RD0RC_0LA1LB_1RF0LG_1RC1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_014_10 : ~halts (TM_from_str "1RB1RD_0LB0LC_1RA1LC_0RE0RF_0RF---_1RG1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB0RC_1LA1RC_0LE0LF_0LF---_1LG1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_014_11 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1LC_1LE0RF_0RG1RF_---1RE_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1RC_1RE0LF_0LG1LF_---1LE_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_014_12 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1LC_1RE0RE_1RF1RE_1LG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1RC_1LE0LE_1LF1LE_1RG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_014_13 : ~halts (TM_from_str "1RB1RD_0LC0RB_1RA1LD_0LE1LD_1RA0LF_1LB1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_014_14 : ~halts (TM_from_str "1RB1RD_0LC0RC_1RD1LB_0LE1RG_---0LF_1LC0LE_0RG0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_014_15 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RC_1RD1LE_---1RF_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LB_1RD1LC_1LD1RE_---1LF_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_014_16 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LA1RC_1LE0RD_0LE1LA_0RC1RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_0RA1LC_1RE0LD_0RE1RA_0LC1LG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_014_17 : ~halts (TM_from_str "1RB1RD_1RC0LG_1RD1RF_1LE0RD_0LE0LA_---0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RG_1LD1LF_1RE0LD_0RE0RA_---0LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_014_18 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1LF_---1RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1RF_---1LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_014_19 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LA---_1LE0RD_0LE1LA_0RG1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_0RA---_1RE0LD_0RE1RA_0LG1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_014_20 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LA1RC_1LE0RD_0LE1LA_0RC1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_0RA1LC_1RE0LD_0RE1RA_0LC1LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_014_21 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD0RF_1RF0LE_0LD1LC_1RC1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LG_1RD0LF_1LF0RE_0RD1RC_1LC1LB_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_014_22 : ~halts (TM_from_str "1RB1RE_0LC---_0LC1LD_1RA1RG_0RF1LF_0LD1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0RC1RD_1LA1LG_0LF1RF_0RD1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_014_23 : ~halts (TM_from_str "1RB1RE_0RC---_1RD1LE_1RE1RD_1LF0RG_0LF1LC_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1LD1RE_1LE1LD_1RF0LG_0RF1RC_0LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_014_24 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RE0LD_0LC1LF_0RB1RA_1LC---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_0LE0RD_0RC1RF_0LB1LA_1RC---_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D C [0] [0] [0;1] [0;1] 5000%N. Qed.
