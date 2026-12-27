(* BEC7_019.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 19) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_019_00 : ~halts (TM_from_str "1RB0RE_0RC0RB_1RD1RG_1LE1RD_0LF0LE_0RA1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LB_1LD1LG_1RE1LD_0RF0RE_0LA1RD_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_019_01 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD1RC_0RE1LA_1LF1RE_1LA0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LG_1RD1LC_0LE1RA_1RF1LE_1RA0RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_019_02 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1RC_0RB0LD_1RF0RG_1RA1LE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD1LC_0LB0RD_1LF0LG_1LA1RE_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_019_03 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_1RD---_0RG1LF_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_1LD---_0LG1RF_1LD0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_019_04 : ~halts (TM_from_str "1RB0RE_1RC0LF_0LD0RE_0LB0LE_0RA1LD_1LB0LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_019_05 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LD0LC_1RA1LD_0RF1RE_1LC1RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_0RD0RC_1LA1RD_0LF1LE_1RC1LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_019_06 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_0RE0LG_1LF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_0LE0RG_1RF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_019_07 : ~halts (TM_from_str "1RB0RF_1LC0LG_---1RD_0RE1RD_1LF1RA_1LG1RE_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_---1LD_0LE1LD_1RF1LA_1RG1LE_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_019_08 : ~halts (TM_from_str "1RB0RG_0LC1RD_0LD1LC_1RA0LE_1LD1LF_---1LD_0RA1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_019_09 : ~halts (TM_from_str "1RB0RG_0RC0RB_1RD1LF_1LE1RD_0LF0LE_0RA1LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LB_1LD1RF_1RE1LD_0RF0RE_0LA1RD_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_019_10 : ~halts (TM_from_str "1RB0RG_0RC1LF_0RD0RA_1RE1RD_1LB0RF_0LE0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RF_0LD0LA_1LE1LD_1RB0LF_0RE0RF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F E [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_019_11 : ~halts (TM_from_str "1RB0RG_1LC1LD_1LA0LC_1RE0RB_---1RF_0RD0RB_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RD_1RA0RC_1LE0LB_---1LF_0LD0LB_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_019_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_0LB1RE_1RF---_1LA0RC_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_0RB1LE_1LF---_1RA0LC_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_019_13 : ~halts (TM_from_str "1RB0RG_1LC1RG_1LD0LC_0LE0RF_1RF---_0RG0LB_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LG_1RD0RC_0RE0LF_1LF---_0LG0RB_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_019_14 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1RC_1LE0LD_0RB1RF_0RA0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD1LC_1RE0RD_0LB1LF_0LA0RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_019_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0RC_1RF0LG_0LA1LC_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_019_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1RA_1LF0LE_1RC0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_019_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE0LD_1LC---_1RG1LF_1LA1LB_0LF0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_019_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA0RD_0LE1LG_1LF---_1LB0LG_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_019_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RC_1LE0RE_0LG0LF_1LG---_1RA1LD") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_019_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1LG_1LC0LF_1RC1LF_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_019_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_1LG1RD_0LA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_019_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RC1LE_1LG0LF_0LA1LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_019_23 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_0RE1RG_1LF0RE_0LF0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA0LC_1LD1LC_0LE1LG_1RF0LE_0RF0RA_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_019_24 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LA1LD_1LE0RA_0RB---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
