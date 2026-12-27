(* BEC7_1185.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1185) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1185_00 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LC_1RA1LE_0LG0LA_---1RB_1RG0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1185_01 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RC_1LE1RD_1LA0LF_0LG1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1185_02 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RC_0RE0RG_1LF0RE_0LF0LA_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1LD0LC_0LE0LG_1RF0LE_0RF0RA_0RG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1185_03 : ~halts (TM_from_str "1RB1LF_1RC0LC_1RD1LG_0LE0RD_1RB0LA_---0LG_1LC0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1185_04 : ~halts (TM_from_str "1RB1LF_1RC0LF_1LD1RC_1LE0LD_1RA1RG_---0RE_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RF_1RD1LC_1RE0RD_1LA1LG_---0LE_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1185_05 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1LC_0LE0RD_1RC1LB_1LG0LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1185_06 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1LE_0LA1LC_1RB1LE_0LG---_0RD1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1185_07 : ~halts (TM_from_str "1RB1LF_1RC1RB_1LD0RB_1RA0LE_0LD1LC_0RG1RF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LB_1RD0LB_1LA0RE_0RD1RC_0LG1LF_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1185_08 : ~halts (TM_from_str "1RB1LF_1RC1RB_1LD1RG_1LE0RD_0LE1LA_0RC1LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LB_1RD1LG_1RE0LD_0RE1RA_0LC1RA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1185_09 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF1LD_0LE0LG_1RA---_1RB1LF_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1185_10 : ~halts (TM_from_str "1RB1LG_0LC1LE_0RD0RC_1LA1RD_0LF1LE_1RC1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1185_11 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA0LD_0LE0RF_0LC---_1RC1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA0RD_0RE0LF_0RC---_1LC1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1185_12 : ~halts (TM_from_str "1RB1LG_0RC1RE_0RD1LA_1LB---_1LF0RE_0LC1LF_0LD0LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat F E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1185_13 : ~halts (TM_from_str "1RB1LG_1LB1RC_1LF1RD_0RE---_1RC0RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1LC_1RF1LD_0LE---_1LC0LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1185_14 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RD1LB_0LF0RE_1LB0RD_0LA---_1LF0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1185_15 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RE0LD_0RB1LE_0LA1RF_---1RB_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1185_16 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD1RB_1LE0LE_0RF0LD_1LA1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LA_1RD1LB_1RE0RE_0LF0RD_1RA1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1185_17 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LC0LD_1LD1RE_1RB1RF_0RG---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1185_18 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1LE_0LG1LE_0LF1LA_0LD---_1RB1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat C B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1185_19 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD1RB_0LE0LF_1RC1LF_1LA1LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1185_20 : ~halts (TM_from_str "1RB1LG_1RC1LD_0LB1RC_0LG1RE_1RF1LE_1RC0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1185_21 : ~halts (TM_from_str "1RB1RA_0LC1RD_1RA1LB_0RA0LE_---0LF_1RG1LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1185_22 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LG1LD_0LE0LD_1LF1RF_0LB0RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RG1RD_0RE0RD_1RF1LF_0RB0LC_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1185_23 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_1RA1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_1LA1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1185_24 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF1RG_---0LC_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF1LG_---0RC_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
