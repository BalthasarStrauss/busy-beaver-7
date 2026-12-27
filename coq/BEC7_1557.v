(* BEC7_1557.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1557) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1557_00 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LD---_1RE1RD_1LF0RE_0LF0LA_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LD_1RD---_1LE1LD_1RF0LE_0RF0RA_1LB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1557_01 : ~halts (TM_from_str "1RB1RA_0LC0RB_1RA1LD_1LC0LE_1LG0LF_---1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1557_02 : ~halts (TM_from_str "1RB1RA_0RC---_1LD0RC_0LD0LE_1RF1LE_1RE1RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD0LC_0RD0RE_1LF1RE_1LE1LG_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1557_03 : ~halts (TM_from_str "1RB1RA_1LC0LE_0RE1LD_1RE0LF_---0RA_0LG0LD_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RE_0LE1RD_1LE0RF_---0LA_0RG0RD_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1557_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC0LA_0RF---_1RG0RA_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC0RA_0LF---_1LG0LA_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1557_05 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_0RC1RF_1RA0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_0LC1LF_1LA0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1557_06 : ~halts (TM_from_str "1RB1RA_1LC1LB_1RE0LD_1LB1LG_1RF0LE_0RF1RA_---0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1557_07 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD---_0RA1LE_1LD0LE_1RG0RF_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD---_0LA1RE_1RD0RE_1LG0LF_1RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1557_08 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0RC_0LD0LE_0RA0LF_1LE1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD0LC_0RD0RE_0LA0RF_1RE1LE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1557_09 : ~halts (TM_from_str "1RB1RA_1RC1RA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1557_10 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RB_1LF0LE_0LD1LC_0RG---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0LB_1RF0RE_0RD1RC_0LG---_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1557_11 : ~halts (TM_from_str "1RB1RB_0RC1RB_1LD1RD_1LE1RF_1RB0LE_1LA0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LB_1RD1LD_1RE1LF_1LB0RE_1RA0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1557_12 : ~halts (TM_from_str "1RB1RB_1LC---_1RF0RD_1LE1RD_0LC0LE_0RG1RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC---_1LF0LD_1RE1LD_0RC0RE_0LG1LA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1557_13 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD0LF_---1LE_1RB0LE_0RA1RG_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LF_1RD0RF_---1RE_1LB0RE_0LA1LG_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1557_14 : ~halts (TM_from_str "1RB1RC_0LC0RB_0RE1RD_0LE1LG_0LF1LE_1RA0LD_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1557_15 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1LF_0LG1RF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1RF_0RG1LF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1557_16 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1RG_1LD1RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1LG_1RD1LF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_1557_17 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RE1LD_1LC0LD_1RF0RB_1RA1RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LE_1LE1RD_1RC0RD_1LF0LB_1LA1LG_---0RE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E D (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [0;1;1;1] [0;0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1557_18 : ~halts (TM_from_str "1RB1RC_1LC---_1LE0RD_1RC1RD_1RG0LF_0LE1LF_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1RE0LD_1LC1LD_1LG0RF_0RE1RF_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_1557_19 : ~halts (TM_from_str "1RB1RD_0LC0RB_0RD1LD_0LE1LD_1RA0LF_1LB1LG_0RA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1557_20 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RF_1LE0LG_1RB0LE_---1RA_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LB_1RD1LF_1RE0RG_1LB0RE_---1LA_0LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=1 *)
Lemma bec7_1557_21 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LC_0RA1LE_1LC0RF_0LC1RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RC_0LA1RE_1RC0LF_0RC1LG_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C D [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1557_22 : ~halts (TM_from_str "1RB1RD_1RC---_1LD0RA_0RE1RD_1LF0RE_0LF0LG_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_1RD0LA_0LE1LD_1RF0LE_0RF0RG_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1557_23 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RC_1LE1LF_---0LD_1LG1LG_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1557_24 : ~halts (TM_from_str "1RB1RD_1RC0RD_0RD---_1LE1RA_1RA1RF_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LD_0LD---_1RE1LA_1LA1LF_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
