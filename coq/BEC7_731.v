(* BEC7_731.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 731) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_731_00 : ~halts (TM_from_str "1RB1LC_0LA0LB_0RD0RG_1RF1RE_1RC---_1LB1RF_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_0LD0LG_1LF1LE_1LC---_1RB1LF_0LC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_731_01 : ~halts (TM_from_str "1RB1LC_0LC1RD_---1LD_1LA0RE_0RD1RF_1RD0LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_731_02 : ~halts (TM_from_str "1RB1LC_1LA0LG_0LD0RB_1RE1RG_0RF1RD_0LA0RE_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_731_03 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD1LA_1LF1RE_---0RB_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD1RA_1RF1LE_---0LB_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_731_04 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA0LF_1RE0RB_1RA1RB_1LA0LG_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_731_05 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD1LG_0RB1LD_1RF0LE_0RF1RB_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_731_06 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RD1LB_1RF0LE_1LD---_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_731_07 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RE0LD_0LC0LA_0RB1RF_1RB0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LE0RD_0RC0RA_0LB1LF_1LB0LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_731_08 : ~halts (TM_from_str "1RB1LC_1RC0LF_1LD0RG_---0RE_1RC1LA_1LB1LF_0RC1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_731_09 : ~halts (TM_from_str "1RB1LD_0RC---_0LD1RE_0LA1RF_1LD0RE_1LB1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_731_10 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RC_1RE0LA_1LF1RB_1LG0RF_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1LD0LC_1LE0RA_1RF1LB_1RG0LF_0RG1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_731_11 : ~halts (TM_from_str "1RB1LD_1RC0LB_1LA0RD_0LE0LA_0RF---_1RG0LC_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RB_1RA0LD_0RE0RA_0LF---_1LG0RC_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_731_12 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RC_1RE0LB_1RC1LE_---1LG_1LE0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_731_13 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RE_1LG1LC_0RC0LF_1LB0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_731_14 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RE_1LG1LC_0RC0LF_1LB0LF_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_731_15 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LE_1LA0RE_1RC0LF_1LG---_0RA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_731_16 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1RF0LG_0LG1LB_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_731_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LF0LF_0RB1LE_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_731_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LF0LG_1LB0RA_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_731_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RB0LE_1LF0LG_1LA---_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_731_20 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RE0LE_1RB0LF_0LG1LE_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_731_21 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_0LF0LG_0RB1LC_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_731_22 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RF0LE_1LF0LG_1LB1LC_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_731_23 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_1LG0LE_1LF0LB_1RC1LF_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_731_24 : ~halts (TM_from_str "1RB1LE_0LC0LB_1RD1LB_0LA1RG_1RF---_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 1000%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.
