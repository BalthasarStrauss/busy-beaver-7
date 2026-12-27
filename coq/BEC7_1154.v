(* BEC7_1154.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1154) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1154_00 : ~halts (TM_from_str "1RB0RB_0LC0RA_1LG1LD_1LE---_1LF0LE_1RA0RC_1RB0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1154_01 : ~halts (TM_from_str "1RB0RB_0LC0RE_1RA1LD_1LC0LF_1LB0RB_1RB0LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1154_02 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LF0LD_1LE0RE_1LB0LG_1RA0LB_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1154_03 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RB0LD_0LE0LG_0LF1LG_1RA---_1RD1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1154_04 : ~halts (TM_from_str "1RB0RB_1LC1LF_1LE1LD_0LE---_0RB0LA_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1154_05 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1LE1LC_1RF0RB_0RC0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1RE1RC_1LF0LB_0LC0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1154_06 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RG0RD_1LF1RE_1RD---_0LC0LF_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1LG0LD_1RF1LE_1LD---_0RC0RF_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=1 *)
Lemma bec7_1154_07 : ~halts (TM_from_str "1RB0RC_0LB1RC_0RD0LE_1LE1RG_1LF---_1LC1RA_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB1LC_0LD0RE_1RE1LG_1RF---_1RC1LA_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G B B [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1154_08 : ~halts (TM_from_str "1RB0RC_0LC0RG_0RD1RC_1LE1RD_0LF0LE_1RA1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LG_0LD1LC_1RE1LD_0RF0RE_1LA1RF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1154_09 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RF1RG_---1RG_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LF1LG_---1LG_0RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1154_10 : ~halts (TM_from_str "1RB0RC_0RC0RG_1RD1LE_1LA1RC_0LF0RA_1LD0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LG_1LD1RE_1RA1LC_0RF0LA_1RD0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1154_11 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RE0LD_0LC0LF_1LF---_1RF1RG_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LE0RD_0RC0RF_1RF---_1LF1LG_1LB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1154_12 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LD1RC_0RE0LD_1LF1RE_1LA1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1RD1LC_0LE0RD_1RF1LE_1RA1RG_---0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1154_13 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RE0LD_1LC0LC_0RB0LF_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1LE0RD_1RC0RC_0LB0RF_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1154_14 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LF0LD_1LE1RF_0RA0LE_1RD0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LG_1RF0RD_1RE1LF_0LA0RE_1LD0LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1154_15 : ~halts (TM_from_str "1RB0RD_0LC---_1RA1LC_1RE1RD_0RF0RG_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1LA1RC_1LE1LD_0LF0LG_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1154_16 : ~halts (TM_from_str "1RB0RD_0LC0RB_1RA1LC_1LE1LF_0RD---_1LG1RG_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1154_17 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RF_1LE0RG_0LF0LE_0RG1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LF_1RE0LG_0RF0RE_0LG1LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1154_18 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RF_1LE0RG_1RF0LE_0LB1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LF_1RE0LG_1LF0RE_0RB1LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1154_19 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LC1LD_0LE0RE_1RF1RB_0RA---_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_0RC1RD_0RE0LE_1LF1LB_0LA---_0LB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1154_20 : ~halts (TM_from_str "1RB0RD_1LC1RD_1LE1LA_1RC1RB_1RB1LF_0RB0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LD_1RE1RA_1LC1LB_1LB1RF_0LB0RG_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1154_21 : ~halts (TM_from_str "1RB0RD_1RC0LA_0LD---_1LD1LE_1RG0LF_0LE1LF_0RG1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1154_22 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD---_0LA1LE_1RA1RF_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RD---_0RA1RE_1LA1LF_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1154_23 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE1LE_1LF0RF_1LG0LD_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_1154_24 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD1RF_0RG1LE_0LF0LE_0RA1LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD1LF_0LG1RE_0RF0RE_0LA1RE_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.
