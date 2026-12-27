(* BEC7_1032.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1032) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1032_00 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0RC_0RE0RG_1LF1RE_0LB0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD0LC_0LE0LG_1RF1LE_0RB0RF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1032_01 : ~halts (TM_from_str "1RB1LB_1RC1LB_0RD0RE_1LE---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RB_0LD0LE_1RE---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1032_02 : ~halts (TM_from_str "1RB1LC_0LA1RF_0LD0LC_1LE0LA_1LA---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1032_03 : ~halts (TM_from_str "1RB1LC_0LC0LF_0LA1RD_1RE---_0LE1LB_1RG0LF_0RG0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1032_04 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE1LD_0RA1LG_0LD0LC_0RB1RA_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1032_05 : ~halts (TM_from_str "1RB1LC_0RC---_1RD0LC_1LA0RE_0RG1RF_1LG0RA_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1LD0RC_1RA0LE_0LG1LF_1RG0LA_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1032_06 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RD_1LE0LF_1LG1RA_---1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1032_07 : ~halts (TM_from_str "1RB1LC_0RC1LE_0LD---_1LA0LG_1RF1LE_1RD0RF_0LD0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1032_08 : ~halts (TM_from_str "1RB1LC_1LA0LC_0LB1RD_1LE---_1RF1LE_0RG0RF_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1032_09 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD0LG_0RB1LD_1RF0LE_0RF1RB_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1032_10 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RE0LD_0LC1LB_1RC0RF_0LF0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LE0RD_0RC1RB_1LC0LF_0RF0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1032_11 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LD1RC_0RB0LD_0RA0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LE_1RD1LC_0LB0RD_0LA0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1032_12 : ~halts (TM_from_str "1RB1LC_1RC0LF_1LD0RG_0LE1LA_0RA---_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1032_13 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1LE_0LA1RD_0LG1LF_1RB1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_1032_14 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LA1LD_0LE0RD_1LF---_0RG0RF_1LG0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat C F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1032_15 : ~halts (TM_from_str "1RB1LD_0LC0RA_1LF1LD_0LE---_1LB1LE_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1032_16 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LA_0LE1LA_1RA0LF_---1LG_1LE1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1032_17 : ~halts (TM_from_str "1RB1LD_0RC0LF_1RD0RC_1LE0LG_---1LA_0RD1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1032_18 : ~halts (TM_from_str "1RB1LD_1LC1LB_1RF0LD_0RE0LG_1RF0RE_0LB1RE_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1032_19 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RG_---1LC_1LB1LF_0RF1LE_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1032_20 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_0RG1RF_0LC---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_0LG1LF_0RC---_0RA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1032_21 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LD0RF_1RF1LE_---1LC_1LG1RF_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LC_0RD0LF_1LF1RE_---1RC_1RG1LF_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1032_22 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD1RE_1LB1RD_0LA---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD1LE_1RB1LD_0RA---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1032_23 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RF_1LE1RD_0RC0LE_0LA0RB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RD1LF_1RE1LD_0LC0RE_0RA0LB_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1032_24 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0RA_1LF0LG_1LB0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.
