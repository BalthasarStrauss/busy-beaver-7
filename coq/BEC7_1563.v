(* BEC7_1563.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1563) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1563_00 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RE0LD_1LB0LD_0RG0RF_0RA1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_1LE0RD_1RB0RD_0LG0LF_0LA1LC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1563_01 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0RG_1RE1RC_1LF1RE_1LG0LF_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD0LG_1LE1LC_1RF1LE_1RG0RF_0LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1563_02 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1LF1LG_1LB1LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1563_03 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0RG_1LA0RC_0LA1RF_1LF1LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_1LD0LG_1RA0LC_0RA1LF_1RF1RD_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1563_04 : ~halts (TM_from_str "1RB0LF_0RC---_0LD1LA_1RE1LD_1LC0LF_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1563_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RB1LA_1RE1RD_1LF0RC_---1LG_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1LB1RA_1LE1LD_1RF0LC_---1RG_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=0001 *)
Lemma bec7_1563_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RF0LD_1LA1LD_0RB0RD_0LA0RG_1LD---") c0.
Proof. solve_bec7_vm 1000%N 2%nat F E E (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1563_07 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD1RC_---1LE_0LG0LA_1LA1LF_0RB1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1563_08 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RC_1LE0LD_0RF0RA_0RG1RE_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1LC_1RE0RD_0LF0LA_0LG1LE_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1563_09 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LC_0LE0RD_1RC1LA_1LB0LG_1LF1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1563_10 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD1LD_1RE0RC_0LA1LB_1LD1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_1563_11 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RB_0RG1RE_1RD1LF_1LE0LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LB_0LG1LE_1LD1RF_1RE0RA_---0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1563_12 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD---_1RA1RE_1LF0RE_0LF0LD_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD---_1LA1LE_1RF0LE_0RF0RD_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1563_13 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1LG0LA_1LD1LA_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1563_14 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD1RB_1LE1RD_0LA0LE_---1LA_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RG_0LD1LB_1RE1LD_0RA0RE_---1RA_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1563_15 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LC0RD_1LA0RE_1RD1RE_0LA1LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_1RC0LD_1RA0LE_1LD1LE_0RA1RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1563_16 : ~halts (TM_from_str "1RB0LG_0LC1RC_1LD1RC_0LA0LE_1RF0LE_0RF0RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1563_17 : ~halts (TM_from_str "1RB0LG_1LC0RF_---1LD_0LE1LD_1RA0LF_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1563_18 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LG1LD_1LE1LB_1RF---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1563_19 : ~halts (TM_from_str "1RB0LG_1LC1LD_1RD1LB_0RC1RE_---0RF_0RE1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1563_20 : ~halts (TM_from_str "1RB0LG_1RC0RB_1RD1RB_0RE---_1LF0RE_0LF0LA_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_1LD1LB_0LE---_1RF0LE_0RF0RA_1LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_1563_21 : ~halts (TM_from_str "1RB0LG_1RC0RD_1RD---_0RE0RB_1RF0LB_1LA0RE_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LD_1LD---_0LE0LB_1LF0RB_1RA0LE_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E G A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1563_22 : ~halts (TM_from_str "1RB0LG_1RC0RF_1RD0RA_1LE1RD_1LB0LE_0RG0LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1LD0LA_1RE1LD_1RB0RE_0LG0RC_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1563_23 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1LD_0RD0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1563_24 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_1RD0LF_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.
