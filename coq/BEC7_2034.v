(* BEC7_2034.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2034) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2034_00 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LC_1LE0RF_0RC0LE_0RG0LA_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LD0RC_1RE0LF_0LC0RE_0LG0RA_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2034_01 : ~halts (TM_from_str "1RB---_1LC1RF_0RD0RC_1LE1RD_1LA0LF_0LG1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2034_02 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_1RC1RD_0RB0LF_0LE1LC_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RE0LD_1LC1LD_0LB0RF_0RE1RC_1LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_2034_03 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RG_1RE1RF_1LF0LF_1LB0LE_0RC0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2034_04 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1LG_1LE1LA_0LF1LD_1RB0LE_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_0LD1RG_1RE1RA_0RF1RD_1LB0RE_0LF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2034_05 : ~halts (TM_from_str "1RB---_1RC0LG_1RD1LC_0LE0RD_1RC1LF_0LA0LB_0LC1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2034_06 : ~halts (TM_from_str "1RB---_1RC0LG_1RD1LC_0LE0RD_1RC1LF_1LA0LB_1RD1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2034_07 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0LB_1RE0LG_1LF1RE_0LG0LF_0RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_0LD0RB_1LE0RG_1RF1LE_0RG0RF_0LB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2034_08 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RD_0LF1RE_0RB1RF_1LG1RF_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LD_0RF1LE_0LB1LF_1RG1LF_0LD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2034_09 : ~halts (TM_from_str "1RB---_1RC0RB_0LD1LC_1RA1LE_0LA1LF_1RC0RG_0LG0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2034_10 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RC_0LD0LE_1RA1RC_---1RG_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LC_0RD0RE_1LA1LC_---1LG_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2034_11 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RF_0LD0LE_1RG1RF_0RC1LB_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LF_0RD0RE_1LG1LF_0LC1RB_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2034_12 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0RE0LD_1LC1RE_1RC0RB_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LF_0LE0RD_1RC1LE_1LC0LB_1LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2034_13 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RF_1LE1RC_1RG0LF_0RB0LE_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LF_1RE1LC_1LG0RF_0LB0RE_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2034_14 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA1LE_1LA1LF_1RG0RE_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2034_15 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_1RF0LE_0LD1LE_0RC0RG_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_1LF0RE_0RD1RE_0LC0LG_0LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2034_16 : ~halts (TM_from_str "1RB0LA_0LC0LB_1RD1LB_0RE---_1RF0RD_1RG1RD_1LA1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_2034_17 : ~halts (TM_from_str "1RB0LA_0LC0RD_0RE1LA_1LE---_0RF---_1RB1RG_1RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_0LE1RA_1RE---_0LF---_1LB1LG_1LF1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2034_18 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RD1LC_1RE0RB_1LB---_1RG1LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1LD1RC_1LE0LB_1RB---_1LG1RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2034_19 : ~halts (TM_from_str "1RB0LA_0LC1RD_1RA1LB_0RA1LE_1RF0LE_0RF0LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_2034_20 : ~halts (TM_from_str "1RB0LA_0RC0LA_1LD1RE_0LD1LB_1RF---_1RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RA_1RD1LE_0RD1RB_1LF---_1LG0LF_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2034_21 : ~halts (TM_from_str "1RB0LA_0RC1LF_1LD1RD_1LA1RE_1LB0RG_0RC1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RF_1RD1LD_1RA1LE_1RB0LG_0LC1LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2034_22 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RF_0RE0RA_1LF---_1LA1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LF_0LE0LA_1RF---_1RA1LG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2034_23 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---1RF_1LB0RG_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_---1LF_1RB0LG_0LD1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2034_24 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RF_0RE0RA_1LA1LE_---1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LF_0LE0LA_1RA1RE_---1LG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.
