(* BEC7_1041.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1041) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1041_00 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LB_1RF0LD_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RB_1LF0RD_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1041_01 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RG_0RD0RF_1LB0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LG_0LD0LF_1RB0LG_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1041_02 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RB_0LF0RF_0RG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LB_0RF0LF_0LG1LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1041_03 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RF_1RB0RF_1RG1RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LF_1LB0LF_1LG1LB_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1041_04 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RC_1LA0RD_1RB1RF_1RG1LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD1LC_1RA0LD_1LB1LF_1LG1RD_1RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1041_05 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RD_1LA0RE_0LB0LD_0RG1RB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LD_1RA0LE_0RB0RD_0LG1LB_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1041_06 : ~halts (TM_from_str "1RB0LA_1LC---_0LD0LC_0RE0RF_1RD1RA_1LE1RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_0RD0RC_0LE0LF_1LD1LA_1RE1LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1041_07 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RE0LD_0LC0RA_1LC0RF_1RG---_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LE0RD_0RC0LA_1RC0LF_1LG---_1RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1041_08 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RF_1RF0RG_0LC0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0LF_1LF0LG_0RC0LD_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1041_09 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RD1LA_0RB1RE_1LF0RG_1RB1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LD1RA_0LB1LE_1RF0LG_1LB1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1041_10 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LF1LA_0RC1RE_0RC0RB_1RG---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1RF1RA_0LC1LE_0LC0LB_1LG---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1041_11 : ~halts (TM_from_str "1RB0LA_1LC1RE_0RD1RC_1LE1RF_1LA---_1LA0RG_0RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_0LD1LC_1RE1LF_1RA---_1RA0LG_0LF0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1041_12 : ~halts (TM_from_str "1RB0LB_0LC0LF_1LD1LC_1RE1LG_0LC1RF_1RE0RF_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C F E [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1041_13 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RE1LD_1LC0LG_0RF0RE_1LA1RF_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1041_14 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LD1LC_1RA0LE_1LF0RE_1LG---_1RC1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1041_15 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LF1LD_0LE1LC_1LC0LA_1RA1LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1041_16 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LF1RD_0RD0RE_1LA1RE_0LG---_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1041_17 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LA0RE_1LB0LE_0RF0LG_1LD0RE_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1041_18 : ~halts (TM_from_str "1RB0LC_0LC0RF_---1LD_1LE0LD_1RB1LA_1RG1RF_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LF_---1RD_1RE0RD_1LB1RA_1LG1LF_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1041_19 : ~halts (TM_from_str "1RB0LC_0RC1RG_0LD0RC_1LE---_1RF0RF_1LA1LF_1LA0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_1041_20 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD0LF_0RE---_1LF1LC_0RB1LE_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LG_0RD0RF_0LE---_1RF1RC_0LB1RE_1LA0LB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [1;1;0] [0;1;0] [1;1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1041_21 : ~halts (TM_from_str "1RB0LC_1RC0LE_1RD1RA_1LA---_0LB1LF_1LB0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RE_1LD1LA_1RA---_0RB1RF_1RB0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1041_22 : ~halts (TM_from_str "1RB0LC_1RC0LF_1RD1RA_1RE---_1LB0RG_0LB1LE_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RF_1LD1LA_1LE---_1RB0LG_0RB1RE_1LE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1041_23 : ~halts (TM_from_str "1RB0LC_1RC0RB_0LD1LF_1LG1RE_0LC---_0LG1LA_1RB1LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1041_24 : ~halts (TM_from_str "1RB0LC_1RC1LA_1RD0RF_1LE0RD_0LB1LE_1LG0LD_0LF---") c0.
Proof. solve_bec7_vm 1000%N 4%nat E D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.
