(* BEC7_048.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 48) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_048_00 : ~halts (TM_from_str "1RB1RB_0RC1RA_1LD1RD_1LE1RF_1RB0LE_1LB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LA_1RD1LD_1RE1LF_1LB0RE_1RB0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_048_01 : ~halts (TM_from_str "1RB1RC_0LC0RA_---0RD_1RE1LG_1LF1RE_0LG0LF_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_---0LD_1LE1RG_1RF1LE_0RG0RF_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_048_02 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1RF_1LE1RD_0LE1LF_1RA1RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_0LD1LF_1RE1LD_0RE1RF_1LA1LG_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_048_03 : ~halts (TM_from_str "1RB1RC_0RC0RC_0LD0RB_1LE---_1LF0LB_1RA0LG_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_048_04 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RE1RF_0LA1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LE1LF_0RA1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_048_05 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1LG_---1RG_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1RG_---1LG_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_048_06 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RF1RD_0RB---_0RC1LA_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LE_0LF1LD_0LB---_0LC1RA_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_048_07 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1LE_---1RG_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1RE_---1LG_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_048_08 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RC_---1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LC_---1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_048_09 : ~halts (TM_from_str "1RB1RC_1LC0LG_1LD0LC_1RE1LA_1RG1RF_0RE---_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_1RD0RC_1LE1RA_1LG1LF_0LE---_1LA0LD")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E C (@nil Sym) (@nil Sym) [0;0;1;0] [0;0;0;1] [1;0;1;1] [0;0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_048_10 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RE0LD_1LB---_1RF0RA_1LG0LA_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_1LE0RD_1RB---_1LF0LA_1RG0RA_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_048_11 : ~halts (TM_from_str "1RB1RC_1LC1RG_1LE1RD_0RC1LA_0LF0RB_0RA0LE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_1RE1LD_0LC1RA_0RF0LB_0LA0RE_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_048_12 : ~halts (TM_from_str "1RB1RC_1RC1RG_1RD1LE_1LA0RC_0RA0LF_0LE1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LG_1LD1RE_1RA0LC_0LA0RF_0RE1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_048_13 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1RF_0RE1RG_0LC1RE_1LB0RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1LF_0LE1LG_0RC1LE_1RB0LF_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_048_14 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0RF_1LE0RG_0LE1LF_0LA0RA_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_0LD0LF_1RE0LG_0RE1RF_0RA0LA_0LD1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_048_15 : ~halts (TM_from_str "1RB1RD_0RC0RD_0RD---_1LE0RA_1LF1RE_0RG0LF_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LD_0LD---_1RE0LA_1RF1LE_0LG0RF_1RE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_048_16 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0LG_1LE0RA_1LF1RE_0RG0LF_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0LD0RG_1RE0LA_1RF1LE_0LG0RF_0RC1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_048_17 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_0RG0LF_---1LD_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_048_18 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LD0RC_0RB1LE_0LA0LB_1LB0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_048_19 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1LE_---1RG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1RE_---1LG_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_048_20 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_1LA1RG_1LF0RE_0LF0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_1RA1LG_1RF0LE_0RF0RA_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_048_21 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_1LC---_1LF0RE_0LF0LG_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_1RC---_1RF0LE_0RF0RG_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_048_22 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC1LD_1RA1RB_0RG1RF_1RB---_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC1RD_1LA1LB_0LG1LF_1LB---_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_048_23 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RE1LD_1LB0LD_---0RF_0RD0RG_1RA0RE") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_048_24 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LD0LC_1LE---_1LF0LG_1LA1RF_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_1RD0RC_1RE---_1RF0RG_1RA1LF_0LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.
