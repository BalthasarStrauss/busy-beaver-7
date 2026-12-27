(* BEC7_1999.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1999) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1999_00 : ~halts (TM_from_str "1RB---_0LC0LA_1RD1LC_0RE0RD_0RF0LB_1LF0LG_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1999_01 : ~halts (TM_from_str "1RB---_0LC0RC_1LE0LD_1LA1LC_1RF1LE_1RG0RF_0LG1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=01 *)
Lemma bec7_1999_02 : ~halts (TM_from_str "1RB---_0LC0RE_1LC1RD_1RE1LF_0RB0LA_0LD1LG_0LD0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1999_03 : ~halts (TM_from_str "1RB---_0LC1LB_1RD1LC_0RE0RD_1LF1RE_0LG0LB_1RB0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1999_04 : ~halts (TM_from_str "1RB---_0LC1LD_1LA0LB_1LG0RE_1RD1RF_1RD1RG_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_1RA0RB_1RG0LE_1LD1LF_1LD1LG_1LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1999_05 : ~halts (TM_from_str "1RB---_0LC1LG_0LD0LC_1RE0RG_0RF0RA_1LD1RF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0RD0RC_1LE0LG_0LF0LA_1RD1LF_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1999_06 : ~halts (TM_from_str "1RB---_0LC1RB_1RF1RD_1LE0RD_0LE1LC_0LG1RG_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_1LF1LD_1RE0LD_0RE1RC_0RG1LG_0LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1999_07 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RC_0LE0LD_1RE1LF_1LE1LA_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LC_0RE0RD_1LE1RF_1RE1RA_0LF1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1999_08 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RC_0LE1LE_1LE1LA_1RG0LF_0RG1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1999_09 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RC_0LD0LE_1LF0LG_0RG1RB_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LC_0RD0RE_1RF0RG_0LG1LB_0RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1000 *)
Lemma bec7_1999_10 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RB_0LE0RB_1LF1RA_1RG0LF_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LB_0RE0LB_1RF1LA_1LG0RF_0LD0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1;0;0;0] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1999_11 : ~halts (TM_from_str "1RB---_0RC1RG_0LC1LD_1RE0LD_0RF1RA_1RF1RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0RC1RD_1LE0RD_0LF1LA_1LF1LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1999_12 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RB_0LE0RF_1RE0LD_1LC1RB_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LB_0RE0LF_1LE0RD_1RC1LB_0RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1999_13 : ~halts (TM_from_str "1RB---_1LC0LB_1RE1LD_1LC0LG_1RB0RF_1RC0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1999_14 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LD_0LB0RG_1RF1LE_1RC0RF_1RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1999_15 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1LE0LE_1RF0LE_0RG1RA_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1RE0RE_1LF0RE_0LG1LA_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1999_16 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_0RE1LF_0RG1RD_1RB1LA_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_0LE1RF_0LG1LD_1LB1RA_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1999_17 : ~halts (TM_from_str "1RB---_1LC0RD_0RD1RC_1LE0RG_1LF1RB_1RD0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0LD1LC_1RE0LG_1RF1LB_1LD0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1999_18 : ~halts (TM_from_str "1RB---_1LC0RE_0LC0LD_1RD1RB_0RB1RF_0RA1RG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RC0RD_1LD1LB_0LB1LF_0LA1LG_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1999_19 : ~halts (TM_from_str "1RB---_1LC0RF_1RD1LC_1RA0RE_0RD1LA_0LG0LF_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F D E [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1999_20 : ~halts (TM_from_str "1RB---_1LC1LD_0RE1LA_1LB0LD_0LG1RF_1RG0RF_1RE1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1999_21 : ~halts (TM_from_str "1RB---_1LC1LF_1LD1RC_0RE0LD_0LC1RF_0RG1RG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RD1LC_0LE0RD_0RC1LF_0LG1LG_0RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1999_22 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LE1RD_0LF0LG_1RG0RD_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RE1LD_0RF0RG_1LG0LD_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1999_23 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RD1RE_0RF1LE_1RA0RG_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LD1LE_0LF1RE_1LA0LG_1LF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1999_24 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0LD_0RG1RF_0RC0RA_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0RD_0LG1LF_0LC0LA_1LG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
