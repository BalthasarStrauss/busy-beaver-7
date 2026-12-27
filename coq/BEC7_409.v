(* BEC7_409.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 409) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_409_00 : ~halts (TM_from_str "1RB---_0LB1LC_1LA0LD_0LE0RF_1RF1LG_0RD0RA_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D F [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_409_01 : ~halts (TM_from_str "1RB---_0LC0RA_0RE1RD_1RC0LG_1LF0RE_0LF0LG_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LA_0LE1LD_1LC0RG_1RF0LE_0RF0RG_0LA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_409_02 : ~halts (TM_from_str "1RB---_0LC0RA_1LE1RD_1RC0LG_1LF0RE_0LF1LD_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LA_1RE1LD_1LC0RG_1RF0LE_0RF1RD_0LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_409_03 : ~halts (TM_from_str "1RB---_0LC0RC_1RD0RC_1LE0LF_1LG1LF_0LD0RA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_409_04 : ~halts (TM_from_str "1RB---_0LC0RD_1LE0LD_0RB0RA_1RF1LG_0RB1RC_0LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_409_05 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RB_1LE1RG_1LA0LD_1LC1LF_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_409_06 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RG_1LE0LE_1RF0LE_0RF1LG_0LC1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_409_07 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LD_0LB0RG_1RF0LE_0RF0RA_0RG1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_409_08 : ~halts (TM_from_str "1RB---_1LC0LD_1LE1LA_1LE1LD_1RF0LE_0RF0RG_1LB1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_409_09 : ~halts (TM_from_str "1RB---_1LC0LG_1LD0LC_1LE1RB_1RF0LA_1RG1LF_1RD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_409_10 : ~halts (TM_from_str "1RB---_1LC0LG_1RB1RD_0RC1RE_1LF1RE_1LD0LF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LB1LD_0LC1LE_1RF1LE_1RD0RF_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_409_11 : ~halts (TM_from_str "1RB---_1LC0RA_0RD0LC_1RE0LF_0RB1RF_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LD0RC_1LE0RF_0LB1LF_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_409_12 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RD0RE_1LF1RE_0LD0LG_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LD0LE_1RF1LE_0RD0RG_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_409_13 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_1LF1RG_1RB1RF_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_1RF1LG_1LB1LF_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_409_14 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_1RE0LG_1LG1RF_1LC0RE_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_1LE0RG_1RG1LF_1RC0LE_0LD1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_409_15 : ~halts (TM_from_str "1RB---_1LC0RD_0LG1LA_0LE0RD_0RF1LB_1RD1LG_1LF0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_409_16 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1RD_1LE1RD_0RF0LE_0RG1RA_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RD1LD_1RE1LD_0LF0RE_0LG1LA_0RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_409_17 : ~halts (TM_from_str "1RB---_1LC0RG_0LC1RD_1LE0RB_1LG1LF_1RC1LE_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RC1LD_1RE0LB_1RG1RF_1LC1RE_0LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_409_18 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0RD_0RF0LE_1LD1LE_1LF1LA_0RB1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_409_19 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LC0RG_1LB1RF_1RC0LE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LE0RD_0RC0LG_1RB1LF_1LC0RE_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_409_20 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0RD_1LF0RE_1RD0RE_0RB0LG_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF0LD_1RF0LE_1LD0LE_0LB0RG_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_409_21 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1LF0RE_0RD1RE_0LC1LG_0LA1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_409_22 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1RC_0RE0LD_0LC1RF_0RG0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RD1LC_0LE0RD_0RC1LF_0LG0LA_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_409_23 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1LE0LD_0RF0RB_0RG1RE_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1RE0RD_0LF0LB_0LG1LE_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_409_24 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RB_1RF0RA_1RG0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0LB_1LF0LA_1LG0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
