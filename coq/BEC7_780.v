(* BEC7_780.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 780) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_780_00 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RC_0RA0LE_0LD1LF_1LE0RG_0RC0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat E B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_780_01 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_0RE0LD_1LC1RE_0LG0RF_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_0LE0RD_1RC1LE_0RG0LF_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_780_02 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RF_0LD0LE_1RG1RF_0RC1LB_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LF_0RD0RE_1LG1LF_0LC1RB_1LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_780_03 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LE0RC_1LG1LF_0LG0LG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_780_04 : ~halts (TM_from_str "1RB---_1RC1RE_1RD1LC_0RE0RD_1LF0LC_0LG1LE_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_780_05 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0RB_1LE1RA_1LF0LE_0RB1LD_0RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1LD0LB_1RE1LA_1RF0RE_0LB1RD_0LC0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A E E (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_780_06 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RD1LC_0RE0RB_1LA1RE_1RG0LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1LD1RC_0LE0LB_1RA1LE_1LG0RD_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_780_07 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RG0RD_1LE0RC_1LA1RE_---1RC_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1LG0LD_1RE0LC_1RA1LE_---1LC_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_780_08 : ~halts (TM_from_str "1RB0LA_0LC0RG_1LD1LB_1RE1LA_0RF0RD_1LC---_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LG_1RD1RB_1LE1RA_0LF0LD_1RC---_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_780_09 : ~halts (TM_from_str "1RB0LA_0LC1RD_1LF1LD_0LE0RG_1LF---_1LA0LG_0RD0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_780_10 : ~halts (TM_from_str "1RB0LA_0LC1RF_1LD0RD_1RE0LD_0RB1RG_1LA---_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LF_1RD0LD_1LE0RD_0LB1LG_1RA---_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_780_11 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1LE_1LA1RF_0RE1RD_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1RE_1RA1LF_0LE1LD_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_780_12 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LB_---1RF_1LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RB_---1LF_1RD0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_780_13 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RF_0RE0RA_---1LF_1LA1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LF_0LE0LA_---1RF_1RA1LG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_780_14 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RD_1RB1RF_1RG1LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LD_1LB1LF_1LG1RC_1RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_780_15 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0RA_1LE0LF_1RC---_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_0RD1LE_1RA0LA_1RE0RF_1LC---_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_780_16 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_---1RF_1LB0RD_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_---1LF_1RB0LD_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_780_17 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA1RD_0RF0RE_0LD1RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA1LD_0LF0LE_0RD1LA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_780_18 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RE0LD_0RE0RD_1RF1LA_1RG1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RE_1LE0RD_0LE0LD_1LF1RA_1LG1LD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_780_19 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1RF0RC_0LG1RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1LF0LC_0RG1LG_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_780_20 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0RD_0RG1LC_---1RF_1LG1RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1RA0LD_0LG1RC_---1LF_1RG1LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_780_21 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE1LA_---0RC_1RF0RE_1RG0RG_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE1RA_---0LC_1LF0LE_1LG0LG_0RC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_780_22 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LE0LD_0RE---_1RF1LE_0RG0RF_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_780_23 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LE1LD_1RE1LC_1RA1LF_---1LG_1RC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_780_24 : ~halts (TM_from_str "1RB0LB_1LC1LF_0RC0RD_1LE1RD_---1LA_1LG1LF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
