(* BEC7_1365.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1365) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1365_00 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA0RG_0RE1RD_1LF1RE_0LA0LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RA0LG_0LE1LD_1RF1LE_0RA0RF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1365_01 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD---_1RF1RE_1RF1RD_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD---_1LF1LE_1LF1LD_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1365_02 : ~halts (TM_from_str "1RB1LA_1RC0RF_0RD0LC_1LE0RA_1LC1RE_1LE0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_0LD0RC_1RE0LA_1RC1LE_1RE0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1365_03 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB1LE_1LF1RG_0RE---_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1365_04 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD0RF_---0LA_1LB0LE_0RG0RC_0LA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1365_05 : ~halts (TM_from_str "1RB1LA_1RC1RE_0LC0LD_---1LA_1RF0RF_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_0RC0RD_---1RA_1LF0LF_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1365_06 : ~halts (TM_from_str "1RB1LB_0LC0LF_0LG0LD_1LE1RE_1LA---_1RG0LF_0RG1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1365_07 : ~halts (TM_from_str "1RB1LB_0LC1LE_1LG1LD_1LA0LA_1RF1LE_0RB0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1365_08 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD1LD_1LE0RD_0LF1LE_1RC1LA_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1365_09 : ~halts (TM_from_str "1RB1LB_1LC1RB_1LD0LC_1RE0RG_1LA0RF_1RD---_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LB_1RD0RC_1LE0LG_1RA0LF_1LD---_0LF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1365_10 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LC_0LE0RD_1RC1LF_---0LG_1LE0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1365_11 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_1RF1RE_1LG0RA_1LC---_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_1LF1LE_1RG0LA_1RC---_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1365_12 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD0LF_0RE0LD_1LC1RE_1RG1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD0RF_0LE0RD_1RC1LE_1LG1LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1365_13 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD0RC_0LD0LE_1RA1RC_1LG1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD0LC_0RD0RE_1LA1LC_1RG1LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1365_14 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD1RC_0RE0LD_1LC1RB_1RE0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LF_1RD1LC_0LE0RD_1RC1LB_1LE0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1365_15 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD1RC_1LE0RC_1RA0LF_0LE1LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LG_1LD1LC_1RE0LC_1LA0RF_0RE1RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1365_16 : ~halts (TM_from_str "1RB1LC_0LC1RD_---1LD_1LA0RE_0RD1RF_1LG0LF_1RD0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1365_17 : ~halts (TM_from_str "1RB1LC_0LC1RD_---1LD_1LA0RE_0RD1RF_1RD0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1365_18 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LD0LB_1LA1LF_1RD---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1365_19 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RD_1LF0LG_1LG0LF_---1RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1365_20 : ~halts (TM_from_str "1RB1LC_1LA0LC_0LB0RD_0RE---_1RE0RF_0RG0RF_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RC_0RB0LD_0LE---_1LE0LF_0LG0LF_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B A [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1365_21 : ~halts (TM_from_str "1RB1LC_1LC0LG_1RD1LB_1LF0RE_1RC0RD_---0RB_1RA0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1365_22 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1LE_0LA1RA_0LG1LF_0RF1LA_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat C B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1365_23 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LA0LC_1RE0RF_1LC1RD_0LG1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LD_1RA0RC_1LE0LF_1RC1LD_0RG1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1365_24 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RF1LD_0LE1LD_1RA0LF_1RB1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.
