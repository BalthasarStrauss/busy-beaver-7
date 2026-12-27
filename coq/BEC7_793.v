(* BEC7_793.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 793) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_793_00 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_0RA1RE_0RF0LB_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_0LA1LE_0LF0RB_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_793_01 : ~halts (TM_from_str "1RB1RE_1RC---_0RD0RG_1LD1RA_1LF0RE_0LF0LA_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_0LD0LG_1RD1LA_1RF0LE_0RF0RA_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_793_02 : ~halts (TM_from_str "1RB1RE_1RC1LG_1LD0LC_1RE1LC_---0RF_1RA0RE_1RC0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_793_03 : ~halts (TM_from_str "1RB1RE_1RC1RD_1RD0RB_0RE0RG_1LF0RE_0LF0LA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LD_1LD0LB_0LE0LG_1RF0LE_0RF0RA_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_793_04 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RC_1RE1LA_1LF0RE_0LF0LG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD1LC_1LE1RA_1RF0LE_0RF0RG_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_793_05 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA1RC_1LE---_1LC---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA1LC_1RE---_1RC---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_793_06 : ~halts (TM_from_str "1RB1RF_0RC0RF_0LC0LD_1RA1RE_1LC0RE_1LD1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LF_0RC0RD_1LA1LE_1RC0LE_1RD1LG_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_793_07 : ~halts (TM_from_str "1RB1RF_1LC---_1RA1RD_1LE0RD_0LE1LC_0RG1LC_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1LA1LD_1RE0LD_0RE1RC_0LG1RC_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_793_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_0LC1LE_0LF1LD_0RG0RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_0RC1RE_0RF1RD_0LG0LB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_793_09 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LC0LD_1RE1LD_1LF1RG_---1RA_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0RC0RD_1LE1RD_1RF1LG_---1LA_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_793_10 : ~halts (TM_from_str "1RB1RF_1LC1RB_0RD0LC_0LB1RE_0RF0RA_1RB1RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_0LD0RC_0RB1LE_0LF0LA_1LB1LG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_793_11 : ~halts (TM_from_str "1RB1RF_1RC---_0LC1LD_1RF1RE_1LC0RE_1LC1RG_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0RC1RD_1LF1LE_1RC0LE_1RC1LG_0LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_793_12 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD0LC_1RA0RE_1LC1RE_0RG---_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RG_1RD0RC_1LA0LE_1RC1LE_0LG---_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_793_13 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD1RA_1LE1RD_0RF0LE_0LD1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LA_1LD1LA_1RE1LD_0LF0RE_0RD1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_793_14 : ~halts (TM_from_str "1RB1RF_1RC0RC_0LD0RD_1RA1LE_1RC0LE_1RG---_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LC_0RD0LD_1LA1RE_1LC0RE_1LG---_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_793_15 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD0RD_1LE1RD_---0RB_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD0LD_1RE1LD_---0LB_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_793_16 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RD_---1RE_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LD_1RB0LD_---1LE_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_793_17 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RC_1RA0RE_1LF1RE_1LD0LF_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0RD1LC_1LA0LE_1RF1LE_1RD0RF_0LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_793_18 : ~halts (TM_from_str "1RB1RG_0LC---_1RD1LC_1RA0RE_0RF1RE_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1LD1RC_1LA0LE_0LF1LE_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_793_19 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0RG_0RE0LD_1LF1RC_1LD1RF_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_0RD0LG_0LE0RD_1RF1LC_1RD1LF_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_793_20 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD1RD_1RE0RC_1LF0RA_0LB1LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD1LD_1LE0LC_1RF0LA_0RB1RB_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_793_21 : ~halts (TM_from_str "1RB1RG_0RC0RE_1RD1RA_1LE1RC_1LF0LE_1LB0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LE_1LD1LA_1RE1LC_1RF0RE_1RB0LE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_793_22 : ~halts (TM_from_str "1RB1RG_0RC1LG_0LD---_1LE0LC_0LF1LC_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_793_23 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_0LC1LB_0LF1RA_1RA---_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0RD_0RC1RB_0RF1LA_1LA---_0RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_793_24 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LC0LD_0LE0RG_0RF1LD_1RD---_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RC0RD_0RE0LG_0LF1RD_1LD---_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
