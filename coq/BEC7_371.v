(* BEC7_371.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 371) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_371_00 : ~halts (TM_from_str "1RB---_0LC0RC_1RD0RC_1LE0LF_1RG1LF_0LD0RA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_371_01 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RC_0LE0LD_1RA0RF_0LB1LB_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LC_0RE0RD_1LA0LF_0RB1RB_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_371_02 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1LC_0LB0RD_0RF0LG_1LG1LA_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_371_03 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0RA_1LE1RD_0LF0LE_0RA0LG_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1LD0LA_1RE1LD_0RF0RE_0LA0RG_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_371_04 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RB_0LE1LG_1RC0LF_1LE1LF_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_371_05 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RG_1LE1RD_1LF0LE_0RB1LC_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LG_1RE1LD_1RF0RE_0LB1RC_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_371_06 : ~halts (TM_from_str "1RB---_0RC1RE_0RD0RA_1RE1RD_1LF1RC_1LB1LG_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_0LD0LA_1LE1LD_1RF1LC_1RB1RG_0RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_371_07 : ~halts (TM_from_str "1RB---_0RC1RF_0LD1RC_1LE0RD_1RB0LE_0LG0RG_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_0RD1LC_1RE0LD_1LB0RE_0RG0LG_0LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_371_08 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1LC_0RE0RD_1LF0LC_0LG1LA_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_371_09 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0LD_1RE1LD_0LA0LF_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_371_10 : ~halts (TM_from_str "1RB---_1LC0LB_1LD0LB_1LE---_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_371_11 : ~halts (TM_from_str "1RB---_1LC0LE_1LD1RC_1LE0LD_0RF0RG_1RB1RE_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1RD1LC_1RE0RD_0LF0LG_1LB1LE_1LA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_371_12 : ~halts (TM_from_str "1RB---_1LC0LG_1LD0LB_1RE1LC_0RF0RE_1RB1RD_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_371_13 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1RB_0RF1RG_1LD1RF_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1LB_0LF1LG_1RD1LF_0LA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_371_14 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_1RE0LD_0RG0RF_1RF1RA_1RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_1LE0RD_0LG0LF_1LF1LA_1LG0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_371_15 : ~halts (TM_from_str "1RB---_1LC0RB_0LF1LD_1LE1LA_0RE1RB_1LF1LG_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_371_16 : ~halts (TM_from_str "1RB---_1LC0RG_0LC1LD_1LE1LE_1RF1LB_0RA1RF_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RC1RD_1RE1RE_1LF1RB_0LA1LF_0LB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_371_17 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0RD_1LF0RE_1RD0LF_0RB0LG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0LD_1RF0LE_1LD0RF_0LB0RG_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_371_18 : ~halts (TM_from_str "1RB---_1LC1LE_1RD0LC_0RD0RE_1LF1RE_1LA0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_371_19 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0LD_1LB0LE_1LF0LF_1RG1LE_1RB0RG") c0.
Proof. solve_bec7_vm 1000%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_371_20 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_0LB1RE_1LF0RG_1RG1RE_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_0RB1LE_1RF0LG_1LG1LE_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_371_21 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1LE0RC_0RF0RC_1RA1RG_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1RE0LC_0LF0LC_1LA1LG_0LF0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_371_22 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE1LD_1RA1RF_0RE0RG_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE1RD_1LA1LF_0LE0LG_0RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_371_23 : ~halts (TM_from_str "1RB---_1LC1RD_0LF1LD_0RB0RE_0RB0RA_1LG0LC_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0RF1RD_0LB0LE_0LB0LA_1RG0RC_0RA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_371_24 : ~halts (TM_from_str "1RB---_1LC1RG_1RD1RC_1LE0RC_0LG0LF_0LE1LD_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1LD1LC_1RE0LC_0RG0RF_0RE1RD_0LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
