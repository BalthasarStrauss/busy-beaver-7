(* BEC7_312.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 312) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_312_00 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD1RG_1LE1RD_1LA0LE_0RA0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LF_1RD1LG_1RE1LD_1RA0RE_0LA0RD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_312_01 : ~halts (TM_from_str "1RB0RF_1RC1RF_1RD0RG_1LE1RD_1LA0LE_0RA0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LF_1LD0LG_1RE1LD_1RA0RE_0LA0RG_0RC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_312_02 : ~halts (TM_from_str "1RB0RG_0LC---_1LD1LC_0RE0LA_0RC1LF_1RA0RD_1RA1RF") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C G (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_312_03 : ~halts (TM_from_str "1RB0RG_0LC1LE_1RD1LC_---1RE_1RA0LF_1LE1LB_0RA1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_312_04 : ~halts (TM_from_str "1RB0RG_0LC1RF_1RD1LC_1LF1LE_---1LF_1RA0LD_0RA1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_312_05 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RF_0RE0LD_0LF1LC_1RB1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LF_0LE0RD_0RF1RC_1LB1LA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_312_06 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD---_1LE1RD_0RF0LE_0LB1RA_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LG_1RD---_1RE1LD_0LF0RE_0RB1LA_1LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_312_07 : ~halts (TM_from_str "1RB0RG_1LC0LB_0LD1LB_1LE---_1RF1LE_0RA0RF_0LA1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_312_08 : ~halts (TM_from_str "1RB0RG_1LC0LB_1LD1LB_1RE---_1RF0LE_0RF0RG_0LA1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_312_09 : ~halts (TM_from_str "1RB0RG_1LC0LE_0RD0LC_0LB1RE_1RF1RG_0LA0RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RE_0LD0RC_0RB1LE_1LF1LG_0RA0LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_312_10 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LA0LC_0RE0RG_1LF1RE_---1LA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LD_1RA0RC_0LE0LG_1RF1LE_---1RA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_312_11 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_---0RF_1RA0RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_---0LF_1LA0LG_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_312_12 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_1RF0RA_1RD---_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_1LF0LA_1LD---_1RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_312_13 : ~halts (TM_from_str "1RB0RG_1RC---_0RD1RA_1LE0RD_0LE0LF_1RA1RC_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_0LD1LA_1RE0LD_0RE0RF_1LA1LC_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_312_14 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1RB_0LE0LB_0RC1LF_1LE0LF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD1LB_0RE0RB_0LC1RF_1RE0RF_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_312_15 : ~halts (TM_from_str "1RB0RG_1RC0RB_0RD1RB_1RE1LG_1LF---_1LA0LF_0LG1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [0;1] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_312_16 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD1RD_1RA0LE_1RA0LF_1LE0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD1LD_1LA0RE_1LA0RF_1RE0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_312_17 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LC0LD_1LF0LE_1LD1RC_0RB0LA_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_312_18 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RB_1RF0LE_0LD1LC_---1RG_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD0LB_1LF0RE_0RD1RC_---1LG_0RA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_312_19 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RF_0RA1LE_0LD0LE_1LC0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1LF_0LA1RE_0RD0RE_1RC0LA_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_312_20 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0RD_0RE1RD_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_0LD0LD_0LE1LD_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_312_21 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0LE_1RB0RG_1LC1LF_---1LC_0RD1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_312_22 : ~halts (TM_from_str "1RB1LA_0LB1RC_1LD0RD_0RE1RD_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_1RD0LD_0LE1LD_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_312_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RC0LE_1LF0LE_1LG1RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_312_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RF1RD_1LE0LD_1RA0LF_0LG1LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.
