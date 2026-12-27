(* BEC7_390.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 390) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_390_00 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LD0RB_0RE1LA_1RF1RE_1LD1RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1RD0LB_0LE1RA_1LF1LE_1RD1LG_---0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E A D [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_390_01 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD1RE_1LA0RA_---0LF_1RG1RF_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD1LE_1RA0LA_---0RF_1LG1LF_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_390_02 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RB_0LE---_1LA1LA_1RG1LC_0RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LB_0RE---_1RA1RA_1LG1RC_0LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_390_03 : ~halts (TM_from_str "1RB0LA_0RC1LF_1LD1RD_1LA1RE_1LF0RG_0RC1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RF_1RD1LD_1RA1LE_1RF0LG_0LC1LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_390_04 : ~halts (TM_from_str "1RB0LA_0RC1LF_1RD0RE_1LE0RE_1LG0LF_1LD0RA_1RF---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat D C (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_390_05 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RE_0RE0RA_1LF1RG_1LA---_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LE_0LE0LA_1RF1LG_1RA---_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_390_06 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0LE_1LA0LG_0RF---_1RG0RA_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0RE_1RA0RG_0LF---_1LG0LA_1LE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_390_07 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1LB0RF_1RB1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1RB0LF_1LB1LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=0001 *)
Lemma bec7_390_08 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RE_1RG0RF_0LE0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LE_1LG0LF_0RE0LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A [1] [0] [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_390_09 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RE_1RB1RF_0LC0RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LE_1LB1LF_0RC0LD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_390_10 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RF_0RD1RF_1RB0LC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LF_0LD1LF_1LB0RC_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_390_11 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1RF0LF_1RB1RF_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1LF0RF_1LB1LF_0LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_390_12 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RE1LA_0RB0LD_---1RF_1RG0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LE1RA_0LB0RD_---1LF_1LG0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_390_13 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RG1LA_---1RE_0RF0RE_1LC0RA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1LG1RA_---1LE_0LF0LE_1RC0LA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_390_14 : ~halts (TM_from_str "1RB0LA_1LC1RE_0LD0LC_0RE1LG_0RF0RB_1LA1RF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_0RD0RC_0LE1RG_0LF0LB_1RA1LF_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_390_15 : ~halts (TM_from_str "1RB0LA_1LC1RF_1LA0RD_1RE0LD_0RB1RE_---1RG_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LF_1RA0LD_1LE0RD_0LB1LE_---1LG_1RE0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_390_16 : ~halts (TM_from_str "1RB0LA_1RC1RB_1LD0LE_0RC1LA_1RF0RD_1RG---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LB_1RD0RE_0LC1RA_1LF0LD_1LG---_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_390_17 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD0RC_0LE0RE_0LF---_0RA0LG_0LA1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=001 *)
Lemma bec7_390_18 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD1RA_1LE0LD_1LF0LA_1LB1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD1LA_1RE0RD_1RF0RA_1RB1LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_390_19 : ~halts (TM_from_str "1RB0LC_0LC0LB_1LE0RD_1RC1RG_0RF1RE_1LG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RB_1RE0LD_1LC1LG_0LF1LE_1RG1LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_390_20 : ~halts (TM_from_str "1RB0LC_0RC---_0LD1LF_1LE1LF_0LA0LB_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_390_21 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD1LG_1LE1LG_0LA1LF_1LE---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_390_22 : ~halts (TM_from_str "1RB0LC_0RC1RB_0LD1LG_1LE0LC_---1RF_1RG1RF_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_0RD1RG_1RE0RC_---1LF_1LG1LF_1RA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_390_23 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1LC_1RE0LD_0RE0RF_1LG1RF_1RF1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_390_24 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD1LG_1LB1LE_1RF0LE_0RF0RD_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
