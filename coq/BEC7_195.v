(* BEC7_195.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 195) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_195_00 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0RG_1LE1RD_0LA0LE_---0RC_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD0LG_1RE1LD_0RA0RE_---0LC_1LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_195_01 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD1RC_0RE---_1LF1RE_0LG0LF_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_0LD1LC_0LE---_1RF1LE_0RG0RF_0RA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_195_02 : ~halts (TM_from_str "1RB1LB_0LC0RD_0LF1LA_1RE0RB_1RB1LF_1LE0RG_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_195_03 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD1RG_1RE0RF_1LA0RA_0RE0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD1LG_1LE0LF_1RA0LA_0LE0RB_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_195_04 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD---_0LE1LD_1RF0LF_1RG0LA_1RD0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_195_05 : ~halts (TM_from_str "1RB1LB_1RC0RG_0LD1RE_1LB0LD_0RF---_1LA1RF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LG_0RD1LE_1RB0RD_0LF---_1RA1LF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_195_06 : ~halts (TM_from_str "1RB1LB_1RC1RF_1LD0RB_1RF0LE_0LG1LC_1RC1RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LF_1RD0LB_1LF0RE_0RG1RC_1LC1LA_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_195_07 : ~halts (TM_from_str "1RB1LC_0LA0LF_0LD0RC_1RE1LB_1RC1LE_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_195_08 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD0LG_1LA0LD_0RE1RF_0LF0RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [0] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_195_09 : ~halts (TM_from_str "1RB1LC_0LC0RC_1RD1LA_1LE1RG_1LF0RE_0LF1RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1LD1RA_1RE1LG_1RF0LE_0RF1LA_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_195_10 : ~halts (TM_from_str "1RB1LC_1LA---_0RD1RC_0RF1RE_1RB1RF_1LG0RD_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA---_0LD1LC_0LF1LE_1LB1LF_1RG0LD_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_195_11 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0LC_1LA0RE_0RG1RF_1LG0RA_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA---_1LD0RC_1RA0LE_0LG1LF_1RG0LA_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_195_12 : ~halts (TM_from_str "1RB1LC_1LA1LD_1RB0LC_1LG1RE_---0RF_0RG1RD_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1LB0RC_1RG1LE_---0LF_0LG1LD_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_195_13 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0RD_1RF1RE_---0RD_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RA0LD_1LF1LE_---0LD_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_195_14 : ~halts (TM_from_str "1RB1LC_1LB1RA_0LD0LC_1RE0RA_1RF---_0RG0RA_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LA_0RD0RC_1LE0LA_1LF---_0LG0LA_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_195_15 : ~halts (TM_from_str "1RB1LC_1LC1RD_---1LD_1LA0RE_0RD1RF_1LG0LF_1RD0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_195_16 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LD1RC_0RB0LD_1RC0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LE_1RD1LC_0LB0RD_1LC0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_195_17 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0RE_1LE0RG_1RA0LF_0LE1LD_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1LD0LE_1RE0LG_1LA0RF_0RE1RD_1LD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_195_18 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LA1RD_1LG1RE_---1RF_1LG0RD_0LF0LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat C B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_195_19 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1RD_0LA1LE_0LG1LF_1RB1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_195_20 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA1RC_1LA0RE_1RF1RD_1LG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA1LC_1RA0LE_1LF1LD_1RG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_195_21 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_---0RF_0LD0RG_0LF0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_195_22 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD1RA_1LB0RF_0LB---_1LG1RF_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_1LD1LA_1RB0LF_0RB---_1RG1LF_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_195_23 : ~halts (TM_from_str "1RB1LD_1LC1RB_0RD0LC_0LB1RE_0RF0RG_1RB0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0LD0RC_0RB1LE_0LF0LG_1LB0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_195_24 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD0RG_1LA---_1LB0LF_1LE0LA_0RC0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
