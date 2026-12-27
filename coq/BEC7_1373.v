(* BEC7_1373.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1373) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1373_00 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_1RB0RE_1LF0LB_1LG0RG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_1373_01 : ~halts (TM_from_str "1RB---_1RC1LG_1LD1RC_0RE0LD_1RF1RA_0LB0RA_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1RD1LC_0LE0RD_1LF1LA_0RB0LA_0RD0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1373_02 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1RF0LE_0LD1LC_0LB1RE_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1LF0RE_0RD1RC_0RB1LE_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1373_03 : ~halts (TM_from_str "1RB0LA_0LC0RD_---1LD_1RE0LF_1LF1RD_1LC0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_---1RD_1LE0RF_1RF1LD_1RC0LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1373_04 : ~halts (TM_from_str "1RB0LA_0LC0RD_0RE1LA_1RE---_1RF0RC_1RG1LE_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_0LE1RA_1LE---_1LF0LC_1LG1RE_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1373_05 : ~halts (TM_from_str "1RB0LA_0LC0RF_---0RD_1LE0RF_1LA1RE_---1RG_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_---0LD_1RE0LF_1RA1LE_---1LG_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1373_06 : ~halts (TM_from_str "1RB0LA_0LC0RG_0RD1RC_1LE1RE_1LA1RF_1RC0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LG_0LD1LC_1RE1LE_1RA1LF_1LC0LB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1373_07 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LF_0RD0LC_1RG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RF_0LD0RC_1LG0LA_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1373_08 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RE_1LA1RF_0LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LE_1RA1LF_0RD0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1373_09 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA0LC_1RB1RF_0LC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA0RC_1LB1LF_0RC0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1373_10 : ~halts (TM_from_str "1RB0LA_1LB0LC_1LA0RD_0RE1RG_1LC1RF_1LD0RC_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB0RC_1RA0LD_0LE1LG_1RC1LF_1RD0LC_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1373_11 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1LF0RC_0RG1RF_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1RF0LC_0LG1LF_0RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1373_12 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1RF0RC_1RB1LG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1LF0LC_1LB1RG_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1373_13 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1RG1RE_1LF0RC_1RB1RF_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_1LG1LE_1RF0LC_1LB1LF_1RB0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1373_14 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LD1LA_0RB1RE_1LF0RG_1RB1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1RD1RA_0LB1LE_1RF0LG_1LB1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1373_15 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RD0LC_1RE1LB_0RG0RB_1LA1RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_1LD0RC_1LE1RB_0LG0LB_1RA1LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1373_16 : ~halts (TM_from_str "1RB0LA_1LC1RA_1RD1LB_1LE0RD_0LF1LA_0RC1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1373_17 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RG_1LF0RE_0RC0LD_1LE1RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LG_1RF0LE_0LC0RD_1RE1LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1373_18 : ~halts (TM_from_str "1RB0LA_1RC1LE_1RD0RC_0LB0RG_1LA1RF_0LA1LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1373_19 : ~halts (TM_from_str "1RB0LA_1RC1LF_0LD0RG_0RF0LE_---1LD_1LA1RF_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1RF_0RD0LG_0LF0RE_---1RD_1RA1LF_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1373_20 : ~halts (TM_from_str "1RB0LB_1LC1LA_1RD0LC_1RE1RF_1LA1LE_0RG1RD_---0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat B F F (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1373_21 : ~halts (TM_from_str "1RB0LC_0LA0RF_1LD0LG_1RE1LA_1RF1LE_0LD0RF_---1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1373_22 : ~halts (TM_from_str "1RB0LC_0LC0RA_1RD0LD_1LE0RD_0LF1LE_1RC1LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1373_23 : ~halts (TM_from_str "1RB0LC_1LA0LE_0RD0RF_1LE1RC_0LB1RA_0RD1RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RE_0LD0LF_1RE1LC_0RB1LA_0LD1LG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1373_24 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LA0LD_1LE1LG_1RF1LD_1RA0RF_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
