(* BEC7_1613.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1613) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_1613_00 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD---_1RE0RF_1LA0RG_0LB0LB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD---_1LE0LF_1RA0LG_0RB0RB_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1613_01 : ~halts (TM_from_str "1RB1LB_1RC1RD_0LC0LD_1RF1RE_1LC0RG_1RA---_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LD_0RC0RD_1LF1LE_1RC0LG_1LA---_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1613_02 : ~halts (TM_from_str "1RB1LC_0LA1RB_1LA0RD_1RE1RC_1LF---_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LB_1RA0LD_1LE1LC_1RF---_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1613_03 : ~halts (TM_from_str "1RB1LC_0LC0RB_1RA1LD_0LE1LD_1RA0LF_---1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1613_04 : ~halts (TM_from_str "1RB1LC_0RC---_1RD1RC_1LE0RD_0LE0LF_1RG1LF_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1LD1LC_1RE0LD_0RE0RF_1LG1RF_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1613_05 : ~halts (TM_from_str "1RB1LC_0RC1LD_1LA0LC_0LF1RE_1RD0RE_1LG1LF_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat C E D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1613_06 : ~halts (TM_from_str "1RB1LC_1LA---_1RC0RD_1LE1RD_1LF0LE_1RG0LF_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA---_1LC0LD_1RE1LD_1RF0RE_1LG0RF_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1613_07 : ~halts (TM_from_str "1RB1LC_1LA0LE_0LD0LG_0RB1LD_1RF1LE_1RB0RF_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1613_08 : ~halts (TM_from_str "1RB1LC_1LA1LD_0LB---_0LC1RE_1RF1LE_0RG0RF_1LC1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1613_09 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0RD_1RE1RC_0RF---_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RA0LD_1LE1LC_0LF---_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1613_10 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0LD_1LE1LD_1RF0LE_0RF0RG_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1613_11 : ~halts (TM_from_str "1RB1LC_1RC---_0LD1LF_1RE1LD_0RE1RF_1LA1LG_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1613_12 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LC1RD_0LA1RE_0RF0RG_0RB1RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LB_0RC1LD_0RA1LE_0LF0LG_0LB1LE_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1613_13 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RE_0LG1LC_0RC0LF_1LB0LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1613_14 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RE_1LG1LC_0RC0LF_1LB0LF_1RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1613_15 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1LC0LA_1RC1RF_1RG1RC_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1613_16 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0RC_1LF1LE_0LB---_1LB0LG_0LG1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1613_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1RF0LG_0LG1RG_0LB1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1613_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LD0RC_0RB1LE_0LF1RB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1613_19 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_1LB0LE_0LF1RD_0RG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1613_20 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1LC_0LA0RD_1LF---_1RC0LG_0LB1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1613_21 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LA_1RA1LG_1LA0LF_1RC1LF_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1613_22 : ~halts (TM_from_str "1RB1LE_1LC0LD_1RA1LD_0LB0RG_1RF1LE_1RB0RF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1613_23 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RA0LD_0LC1LB_0RF1RE_---0RG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LA0RD_0RC1RB_0LF1LE_---0LG_0RC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1613_24 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RD0LD_0LE1LG_1LA0RC_1RA0RB_0LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
