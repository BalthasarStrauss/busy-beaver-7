(* BEC7_495.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 495) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_495_00 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0RC_1LG0LE_0LF1RG_1RA---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_495_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RF_1LA0LE_0LD---_0RC0RG_0LD0RB") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_495_02 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD1RC_1LA0LE_0LF1LD_0LG0RF_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_495_03 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0RA_1LF0LG_1RB1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_495_04 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_---1LE_0RC1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_495_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RD0LE_1LF0LG_1LA0RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_495_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RG0LE_1LA0LF_---1LE_---1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_495_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LA0LE_1LD0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_495_08 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_1LF0LG_0RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_495_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_1RF0LG_0LG1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_495_10 : ~halts (TM_from_str "1RB1LE_0LC0RB_1LD1LC_0LE---_1RF0LA_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_495_11 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RD1LD_1RA1LG_1LA1RF_0LC0LA_---1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_495_12 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LE0LD_0LE1LG_1LA0RC_1RA0RB_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_495_13 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_0LE0LF_0LG1RE_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_495_14 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RD_1LE0RD_0LA0LF_1LG1RA_0LB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_495_15 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_0LA---_1RB0LE_1RG0RF_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_0RA---_1LB0RE_1LG0LF_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_495_16 : ~halts (TM_from_str "1RB1LE_1LC---_1LD1RC_0LE0LD_1RF0RC_1RG0RA_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_1RD1LC_0RE0RD_1LF0LC_1LG0LA_0RF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_495_17 : ~halts (TM_from_str "1RB1LE_1LC0LF_1LD1RC_0RB0LE_---1LA_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_495_18 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LD1LC_1RE0LF_1RB1RB_1LG0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_495_19 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LE0LD_1RE---_1LF1RB_1RG0LF_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_495_20 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LD0LB_1RB1LG_0LA0RF_1RE0RE_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_495_21 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RD1LC_1RD1RA_1LA0LE_1RG0RF_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_495_22 : ~halts (TM_from_str "1RB1LE_1LC1LG_1LD0LB_1RA0RG_1RF0LE_0RF0RA_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_495_23 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LD0LC_1RA0RF_0RD1RE_0RG0LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RD0RC_1LA0LF_0LD1LE_0LG0RB_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_495_24 : ~halts (TM_from_str "1RB1LE_1RC0LC_1RD1LG_0LA0RD_1LB1LF_---1LD_1LC1RB") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
