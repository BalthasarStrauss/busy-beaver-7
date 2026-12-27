(* BEC7_1129.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1129) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1129_00 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1RC_1LE0LD_0RF0LD_0RB1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1LC_1RE0RD_0LF0RD_0LB1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1129_01 : ~halts (TM_from_str "1RB1RF_1RC0RC_0LD0LF_1RA1LE_1RC0LE_0RG1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LC_0RD0RF_1LA1RE_1LC0RE_0LG1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1129_02 : ~halts (TM_from_str "1RB1RF_1RC0RD_1RD0LB_1RE---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LD_1LD0RB_1LE---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1129_03 : ~halts (TM_from_str "1RB1RF_1RC0RF_0LC0LD_1RA1RE_1LC0RE_1LD1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LF_0RC0RD_1LA1LE_1RC0LE_1RD1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1129_04 : ~halts (TM_from_str "1RB1RF_1RC1LA_1RD1LC_0LE0RD_0RB1LB_1RD0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1129_05 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD1RF_1LE1RD_0LE1LA_0LE---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1LC_0LD1LF_1RE1LD_0RE1RA_0RE---_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1129_06 : ~halts (TM_from_str "1RB1RG_0LC---_1RF1RD_1LE0RD_0LE0LC_0RG1RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1LF1LD_1RE0LD_0RE0RC_0LG1LA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1129_07 : ~halts (TM_from_str "1RB1RG_0LC0RG_1RF1LD_0RE0LD_0LA1RC_0RG---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LG_1LF1RD_0LE0RD_0RA1LC_0LG---_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1129_08 : ~halts (TM_from_str "1RB1RG_0LC1RE_1RB1LD_1LC0LF_0RE0RA_1LD0LD_0LE---") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1129_09 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RC_0RE0LD_0LF1RF_1RE0RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LC_0LE0RD_0RF1LF_1LE0LG_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1129_10 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0RA_1RE0LE_1LF1RD_0LD0LG_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1LD0LA_1LE0RE_1RF1LD_0RD0RG_0LB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G D [1;0] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1129_11 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0RE_1LE1RC_0LF0LE_0RG1LD_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1LD0LE_1RE1LC_0RF0RE_0LG1RD_0LA1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1129_12 : ~halts (TM_from_str "1RB1RG_0RC1LD_1LD---_1LE0LB_1LF0LE_1RG1LE_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1129_13 : ~halts (TM_from_str "1RB1RG_1LC---_1RD1RC_1LE0RC_1RA0LF_0LE1LD_1LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1LD1LC_1RE0LC_1LA0RF_0RE1RD_1RG1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1129_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC0LA_0RB1RF_1RB0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC0RA_0LB1LF_1LB0LE_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1129_15 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RA0LD_0LE1LB_1LF0LD_1LC---_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LA0RD_0RE1RB_1RF0RD_1RC---_1LB1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=001 *)
Lemma bec7_1129_16 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LD0LC_1RE0LB_0RF---_1RG1RD_0RA0RF") c0.
Proof. solve_becpos7_vm 1000%N 0%nat B D (@nil Sym) (@nil Sym) [1;0;1] [0;0;1] [0;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1129_17 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1LD_1RB0LD_0RA1RF_1RA0RC_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_---1RD_1LB0RD_0LA1LF_1LA0LC_0RE0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1129_18 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD1RC_0RB0LD_---1LF_1RF0RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD1LC_0LB0RD_---1RF_1LF0LG_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=01 *)
Lemma bec7_1129_19 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0LC_1RE0LE_0RF---_1LC0RG_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0RD0RC_1LE0RE_0LF---_1RC0LG_0LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C D [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1129_20 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LE1LD_1LC0LC_1RF1LE_0RA0RF_---1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1129_21 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LC1LA_0RF1RE_1RD---_1LC1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LD_0RC1RA_0LF1LE_1LD---_1RC1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1129_22 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RB_1LE0LE_0RF0LD_1LA1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LB_1RE0RE_0LF0RD_1RA1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1129_23 : ~halts (TM_from_str "1RB1RG_1RC0RE_0RD---_1LE0RD_0LE0LF_1RA1LF_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LE_0LD---_1RE0LD_0RE0RF_1LA1RF_0RF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1129_24 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RF_0RF1LE_1RC0LE_1LD1RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LF_0LF1RE_1LC0RE_1RD1LA_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.
