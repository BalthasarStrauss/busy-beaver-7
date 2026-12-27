(* BEC7_1958.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1958) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1958_00 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LF_1LA1LA_---1LG_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1958_01 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE1LF_1LG0LD_1LE0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1958_02 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE1LF_1LG0LD_1LE0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1958_03 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0RF_1RA0LG_---1RD_1RC1RF_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB1RC_1RD0LF_1LA0RG_---1LD_1LC1LF_0RD1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1958_04 : ~halts (TM_from_str "1RB1RE_0LC0LG_1LE0LD_1LB1LB_1RF1LE_0RA0RF_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1958_05 : ~halts (TM_from_str "1RB1RE_0LC0RB_0RE1RD_0LE1LG_0LF1LE_1RA0LD_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1958_06 : ~halts (TM_from_str "1RB1RE_0RC---_0LC1LD_1RA1RG_0RF1LF_0LD1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_0RC1RD_1LA1LG_0LF1RF_0RD1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1958_07 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_0RE0RG_1LF0RE_0LF0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_0LE0LG_1RF0LE_0RF0RA_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1958_08 : ~halts (TM_from_str "1RB1RE_1LB0LC_1LD0RG_0RA0LD_1RF---_1RG0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB0RC_1RD0LG_0LA0RD_1LF---_1LG0LF_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1958_09 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC1LD_1RA1LD_0RG0RF_0LE1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC1RD_1LA1RD_0LG0LF_0RE1LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1958_10 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC1LD_1RA1LD_1RG0RF_0LE1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC1RD_1LA1RD_1LG0LF_0RE1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1958_11 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RD1RC_1LE---_1LF0RE_0LF1LA_1RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_0LD1LC_1RE---_1RF0LE_0RF1RA_1LC1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1958_12 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RE0LD_0LC1LF_0RB1RA_---1LC_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1LE0RD_0RC1RF_0LB1LA_---1RC_1LB0RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1958_13 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LE0LD_1LB0LD_0RF0RB_0RB---_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_0RE0RD_1RB0RD_0LF0LB_0LB---_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1958_14 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LD1RC_0LD1LA_---0RF_1LD0RF_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_1RD1LC_0RD1RA_---0LF_1RD0LF_0LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1958_15 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RC_0LA1LD_0LF0LG_1LA1LG_1LE1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1958_16 : ~halts (TM_from_str "1RB1RE_1RC1LA_1RD0RC_0LB1RG_0LF1LF_0LA1LE_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1958_17 : ~halts (TM_from_str "1RB1RE_1RC1LB_0LD0RC_0RB0LA_1LF0LE_1LG0LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1958_18 : ~halts (TM_from_str "1RB1RE_1RC1LB_0LD0RC_0RB1LE_0LF1LF_0RD0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1958_19 : ~halts (TM_from_str "1RB1RE_1RC1RD_0RD---_1LA1RD_0RG1LF_0LF0LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LD_0LD---_1RA1LD_0LG1RF_0RF0RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1958_20 : ~halts (TM_from_str "1RB1RE_1RC1RD_0RD0RD_1LA1RG_1LF0RE_0LF0LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LD_0LD0LD_1RA1LG_1RF0LE_0RF0RA_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1958_21 : ~halts (TM_from_str "1RB1RE_1RC1RD_1RD0RG_0RE---_1LF0RE_0LF0LA_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LD_1LD0LG_0LE---_1RF0LE_0RF0RA_0RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1958_22 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD0RG_0LA---_1LF0RE_0LF0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_1LD0LG_0RA---_1RF0LE_0RF0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1958_23 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RD1LC_---1RE_1LA0RF_0RG1RF_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RB_1LD1RC_---1LE_1RA0LF_0LG1LF_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1958_24 : ~halts (TM_from_str "1RB1RF_0LC0RB_0RE1LD_1LC0LD_0RG1RF_1LA1RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LB_0LE1RD_1RC0RD_0LG1LF_1RA1LA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.
