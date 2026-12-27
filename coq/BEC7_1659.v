(* BEC7_1659.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1659) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1659_00 : ~halts (TM_from_str "1RB1RA_0LC1LG_1LE1LD_1LB1LF_1RF0LC_0LE0RA_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat C A B [0] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1659_01 : ~halts (TM_from_str "1RB1RA_0RC1RG_1LD0RC_0LD0LE_1RF1LE_1LE0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LG_1RD0LC_0RD0RE_1LF1RE_1RE0LA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1659_02 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA1LD_1LB0RE_1RD1RF_---0RD_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RG_0LA1RD_1RB0LE_1LD1LF_---0LD_0RB0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1659_03 : ~halts (TM_from_str "1RB1RA_1LC0LG_1RD1LB_1LA0RE_0LF0RE_1RC---_0LF1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1659_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LG_0RB1RF_1RB1RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC1RG_0LB1LF_1LB1LE_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1659_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RE0RF_1RG0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LE0LF_1LG0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1659_06 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LA1RF_1RG0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RA1LF_1LG0LA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1659_07 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_1RG1RF_1LA0RC_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_1LG1LF_1RA0LC_1RB0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1659_08 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LG_0RA1RF_1LA0RC_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RG_0LA1LF_1RA0LC_1LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1659_09 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0RF0RE_0RG1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0LF0LE_0LG1LC_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1659_10 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0RG0RF_0RG---_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0LG0LF_0LG---_1RD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1659_11 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_1RA0RF_1RG---_0LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_1LA0LF_1LG---_0RG1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1659_12 : ~halts (TM_from_str "1RB1RA_1LC1LB_1RA0RD_0RE1RD_0RF---_1LG0RE_0LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RB_1LA0LD_0LE1LD_0LF---_1RG0LE_0RG1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1659_13 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RF1LD_1LE0LD_0LB0RA_---1RG_1RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1LF1RD_1RE0RD_0RB0LA_---1LG_1LF1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1659_14 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RB_1LF0LE_0LD1LC_1RE---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0LB_1RF0RE_0RD1RC_1LE---_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1659_15 : ~halts (TM_from_str "1RB1RB_0LC0RE_1LD1LC_1RA1LF_1RB0RB_1LE0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1659_16 : ~halts (TM_from_str "1RB1RB_0RC0RB_1RD1LG_1LE---_1LF1RE_0LG0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LB_1LD1RG_1RE---_1RF1LE_0RG0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1659_17 : ~halts (TM_from_str "1RB1RB_1LC---_1LD1RC_0LE0LD_1RE0RF_1LG1RF_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC---_1RD1LC_0RE0RD_1LE0LF_1RG1LF_0RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1659_18 : ~halts (TM_from_str "1RB1RB_1LC0RA_0LF1LD_0LE---_1LB0LE_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1659_19 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LC1LD_1RE0LA_---1RF_0RD0RG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0RC1RD_1LE0RA_---1LF_0LD0LG_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1659_20 : ~halts (TM_from_str "1RB1RC_0LA1RG_0RD0LC_1LE1RF_1LC1RE_---0RG_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LG_0LD0RC_1RE1LF_1RC1LE_---0LG_1LE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1659_21 : ~halts (TM_from_str "1RB1RC_0RC---_0LD1RA_1RE1RF_1LD1RB_1LG0RF_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_0RD1LA_1LE1LF_1RD1LB_1RG0LF_0RG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1659_22 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RB_0LD0LE_1RA0LF_1RF0RG_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1RD0LB_0RD0RE_1LA0RF_1LF0LG_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1659_23 : ~halts (TM_from_str "1RB1RC_1LA0RE_---1RD_1RE1RD_1LF0RD_1RA0LG_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LE_---1LD_1LE1LD_1RF0LD_1LA0RG_0RF1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1659_24 : ~halts (TM_from_str "1RB1RC_1LA1RA_0RB1LD_0RG0LE_1RF0LD_0LB0RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LA_0LB1RD_0LG0RE_1LF0RD_0RB0LC_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A E E [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.
