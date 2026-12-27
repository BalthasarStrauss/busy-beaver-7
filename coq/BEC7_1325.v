(* BEC7_1325.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1325) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1325_00 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD0RC_0LA1RC_1LF1RC_---0LG_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_1325_01 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD1RB_0LA---_1RF0LE_0RG0RB_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RG_1LD1LB_0RA---_1LF0RE_0LG0LB_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_1325_02 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD1RC_1LA0LD_0RF0RG_1RA1RC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD1LC_1RA0RD_0LF0LG_1LA1LC_---1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1325_03 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RC_0LE1RB_1LG1RF_0LA1LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1325_04 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_1LE0LF_1RC0LA_1LA1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1325_05 : ~halts (TM_from_str "1RB1LF_0LC0RG_0LE1LD_1LB1LA_0RF1RB_1LA---_1RC0RB") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1325_06 : ~halts (TM_from_str "1RB1LF_0LC1RF_---1LD_1LE1RD_0RA0LE_1RG0RF_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LF_---1RD_1RE1LD_0LA0RE_1LG0LF_1RD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1325_07 : ~halts (TM_from_str "1RB1LF_0RC1LB_1LA0LD_1RE1LD_1RC0RE_0LB1LG_---0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1325_08 : ~halts (TM_from_str "1RB1LF_0RC1RE_0RD1RA_1LA0LG_1RD1RB_0LA0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_0LD1LA_1RA0RG_1LD1LB_0RA0RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1325_09 : ~halts (TM_from_str "1RB1LF_1LB0LC_0RD1RE_1LA0RC_1RD0LG_---1LD_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1325_10 : ~halts (TM_from_str "1RB1LF_1LC---_1RD0LC_0RD1RE_1LA1LC_0LG1RG_0RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1325_11 : ~halts (TM_from_str "1RB1LF_1LC0LF_1LD1RC_1LE0LD_1RA1RG_---0RE_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RF_1RD1LC_1RE0RD_1LA1LG_---0LE_0LA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1325_12 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RE0LD_0LC1LB_1RF0RB_0RG1LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LE0RD_0RC1RB_1LF0LB_0LG1RC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1325_13 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RE0LD_0LC1LF_1RF1RB_1RG0LE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LE0RD_0RC1RF_1LF1LB_1LG0RE_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1325_14 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD1LB_1LE---_0LF1LE_1RG0LE_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1325_15 : ~halts (TM_from_str "1RB1LF_1LC1RC_1LA0RD_0RC0RE_1LC---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LC_1RA0LD_0LC0LE_1RC---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=01 *)
Lemma bec7_1325_16 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD0LE_1LF1LC_0LD0RA_1LA1LG_1RC---") c0.
Proof. solve_bec7_vm 1000%N 2%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1325_17 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1LE_0LA1LC_1RB1LE_0RF1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1325_18 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LC1RD_0LE0RC_0LA1LE_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1325_19 : ~halts (TM_from_str "1RB1LF_1RC1LA_1RD---_1LE0RD_0LB1LE_1RE0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1325_20 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD0RC_0LE1LF_---1LA_0LA1LF_0LD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1325_21 : ~halts (TM_from_str "1RB1LF_1RC1RB_1LD0RB_1RA0LE_0LD1LC_---1RG_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LB_1RD0LB_1LA0RE_0RD1RC_---1LG_0LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1325_22 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD1RC_1LA0LD_0RF---_1RA0RG_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD1LC_1RA0RD_0LF---_1LA0LG_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1325_23 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD1RC_1LE0RD_0LE0LA_---1LA_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD1LC_1RE0LD_0RE0RA_---1RA_0LC0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1325_24 : ~halts (TM_from_str "1RB1LG_0LC0LE_1LD1RC_0LG1LE_1RF1LE_0RB0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.
