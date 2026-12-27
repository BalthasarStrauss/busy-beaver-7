(* BEC7_1260.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1260) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1260_00 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0RG0RF_0RG---_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0LG0LF_0LG---_1LB1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1260_01 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0RG1RF_0LB---_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0LG1LF_0RB---_1RD0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1260_02 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_1LD0RF_0RE0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_1RD0LF_0LE0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1260_03 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LC0LD_1RE1LF_0RA0RC_1RA1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LG_0RC0RD_1LE1RF_0LA0LC_1LA1RD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1260_04 : ~halts (TM_from_str "1RB1RB_0RC1RA_1LD0RC_0LE---_1LF0LC_1RG1LE_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1260_05 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD1RC_0LD1LE_1RA1RG_1LE---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD1LC_0RD1RE_1LA1LG_1RE---_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1260_06 : ~halts (TM_from_str "1RB1RB_1LC0RE_0RD1RC_1LE1RA_1LF0RG_1RC0LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_0LD1LC_1RE1LA_1RF0LG_1LC0RF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1260_07 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LC1LD_1RE0LA_---1RF_0RD1LA_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0RC1RD_1LE0RA_---1LF_0LD1RA_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1260_08 : ~halts (TM_from_str "1RB1RB_1RC0LF_0LD0RC_0RE1LE_1RG1LA_---0LB_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1260_09 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1LF_---1RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1RF_---1LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1260_10 : ~halts (TM_from_str "1RB1RC_1LC1LA_1RE0LD_1LC1LG_1RA0RF_0RE---_0LE0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1260_11 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0RD_1RE1RD_1LF0RE_0LF0LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC---_1RD0LD_1LE1LD_1RF0LE_0RF0RG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1260_12 : ~halts (TM_from_str "1RB1RC_1RC1RA_1LD---_1LF0LE_1LE1LD_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1260_13 : ~halts (TM_from_str "1RB1RD_0LC---_1LD0RD_1RE0RA_1LF1RC_1LG1RF_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC---_1RD0LD_1LE0LA_1RF1LC_1RG1LF_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1260_14 : ~halts (TM_from_str "1RB1RD_0LC0LB_1RA1LC_1RE0RG_0RF---_1LB1RF_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RB_1LA1RC_1LE0LG_0LF---_1RB1LF_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1260_15 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LD0RB_0RG0LE_0LD1LF_0RB---_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LB_1RD0LB_0LG0RE_0RD1RF_0LB---_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1260_16 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA0RC_1LB1RE_0LF0LD_---1LG_0RB0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1260_17 : ~halts (TM_from_str "1RB1RD_1RC1LE_0LA0RC_1LE---_1LB0LF_0LD1LG_1LD1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1260_18 : ~halts (TM_from_str "1RB1RE_0LC---_1RD1LC_1RA0RE_1RF1RE_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1LD1RC_1LA0LE_1LF1LE_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1260_19 : ~halts (TM_from_str "1RB1RE_0LC1LA_1LD1LC_1RA1RG_0LF0RE_1RA---_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1260_20 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LE0LD_0LC1LB_0LF0RG_1RA0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RE0RD_0RC1RB_0RF0LG_1LA0LE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1260_21 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD0RF_0LD0LA_1LD0RE_1LA1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LG_1RD0LF_0RD0RA_1RD0LE_1RA1LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1260_22 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD0RB_0RE---_1LF0RE_0LF0LA_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_1LD0LB_0LE---_1RF0LE_0RF0RA_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1260_23 : ~halts (TM_from_str "1RB1RF_0LC0RD_1RB1LD_1LE0LG_0LF---_1RA0RF_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LD_1LB1RD_1RE0RG_0RF---_1LA0LF_1RC0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1260_24 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LA1RC_1LC1RE_1RD---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RD_1RA1LC_1RC1LE_1LD---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.
