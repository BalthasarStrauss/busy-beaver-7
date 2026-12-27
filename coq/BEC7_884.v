(* BEC7_884.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 884) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_884_00 : ~halts (TM_from_str "1RB---_0LB0LC_1LD1RD_0RE0LC_1RF1RA_0RG0LC_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1RD1LD_0LE0RC_1LF1LA_0LG0RC_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_884_01 : ~halts (TM_from_str "1RB---_0LB0RC_1LD0RG_1RE0LD_0RF1RE_1LC1RB_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1RD0LG_1LE0RD_0LF1LE_1RC1LB_1LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_884_02 : ~halts (TM_from_str "1RB---_0LC0LE_0LD1LB_1RA1LC_1RA1LF_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_884_03 : ~halts (TM_from_str "1RB---_0LC0LG_1LE1LD_1RC0LB_1RF1LE_0RA0RF_0LB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_884_04 : ~halts (TM_from_str "1RB---_0LC0RA_1LG1RD_1LE1RF_1LF1RE_0RB0LF_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LA_1RG1LD_1RE1LF_1RF1LE_0LB0RF_0LD0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_884_05 : ~halts (TM_from_str "1RB---_0LC0RF_1LD0RC_1RE0LD_0RF1RE_1LC0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1RD0LC_1LE0RD_0LF1LE_1RC0LG_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_884_06 : ~halts (TM_from_str "1RB---_0LC1LB_1RD0LD_1RE1LG_0LF0RE_0RB1LF_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_884_07 : ~halts (TM_from_str "1RB---_0LC1LD_1LA1LD_0LB1LE_1RF0LE_0RF0RG_1RD1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat E F G [1] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_884_08 : ~halts (TM_from_str "1RB---_0LC1LE_1LD1LB_1LA0LB_1RF0LE_0RF1RG_0LG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F G [1] [1] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_884_09 : ~halts (TM_from_str "1RB---_0LC1RC_0RE0LD_1LC0LB_1RF1LA_0RG0LB_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LC_0LE0RD_1RC0RB_1LF1RA_0LG0RB_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;0;1] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_884_10 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RG_1LE1RD_0LF0LE_0RA0LB_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0LG_1RE1LD_0RF0RE_0LA0RB_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_884_11 : ~halts (TM_from_str "1RB---_0RC0LF_0LD1RC_1LE0RB_1LB0LB_1LA0LG_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_884_12 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RA_0RE0RC_0LF1LE_1LB0RB_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD1LA_0LE0LC_0RF1RE_1RB0LB_0RB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_884_13 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LC_0LE0RB_0LF1LC_1RG0LE_0RG0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G C [0;1] [0;1] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_884_14 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RB_1LE1RC_0RF0LE_0LD1RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1LD0LB_1RE1LC_0LF0RE_0RD1LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_884_15 : ~halts (TM_from_str "1RB---_0RC1LB_1RD0RG_1LE1RD_0LF0LE_0RA0LD_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1LD0LG_1RE1LD_0RF0RE_0LA0RD_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=001 *)
Lemma bec7_884_16 : ~halts (TM_from_str "1RB---_0RC1RB_0RD1RF_1LE0RB_0LE1RF_1LG0RC_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_0LD1LF_1RE0LB_0RE1LF_1RG0LC_1RA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B E E [0] [0] [0;0;1] [0;0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=10 d1=11 *)
Lemma bec7_884_17 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RB_1LE0LF_1LG1LA_1LG0LG_1RB1LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat F C C [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_884_18 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RB_1LE0RG_0LF0LE_1RC0LG_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LB_1RE0LG_0RF0RE_1LC0RG_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_884_19 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RG_0RE1LD_1RF0LC_1RC0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0RD0LG_0LE1RD_1LF0RC_1LC0LC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_884_20 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RB_1LE1RC_1LF0LE_0RG0LE_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LB_1RE1LC_1RF0RE_0LG0RE_1RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_884_21 : ~halts (TM_from_str "1RB---_1LB0RC_1RD0RC_1LE0LF_1RG1LF_0LD0RA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_884_22 : ~halts (TM_from_str "1RB---_1LB1RC_0RA1LD_0LE0RC_0RF1LE_1RG0LD_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_0LA1RD_0RE0LC_0LF1RE_1LG0RD_1LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_884_23 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LD_0LB0RF_0LF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_884_24 : ~halts (TM_from_str "1RB---_1LC0LE_1LD1LD_1LA0LG_1RF1LE_0RB0RF_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
