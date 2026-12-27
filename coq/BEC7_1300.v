(* BEC7_1300.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1300) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1300_00 : ~halts (TM_from_str "1RB0RC_1LA1LE_0RD0RC_1LB1RG_1RD0LF_0LE---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1300_01 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE0LD_1LC0LC_1LG1RF_1RA0RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE0RD_1RC0RC_1RG1LF_1LA0LG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1300_02 : ~halts (TM_from_str "1RB0RC_1RC0RE_0RD1RG_1LA1RD_1LF---_0LB0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LE_0LD1LG_1RA1LD_1RF---_0RB0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1300_03 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RA1RG_1RE1LD_0RF1RE_1LG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1LA1LG_1LE1RD_0LF1LE_1RG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1300_04 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0LF_1LE0RE_1RB0LE_0RG1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD0RF_1RE0LE_1LB0RE_0LG1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1300_05 : ~halts (TM_from_str "1RB0RD_1LC0LD_0LE1LD_0LB0LF_1RF---_1RG0LF_0RG1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1300_06 : ~halts (TM_from_str "1RB0RD_1LC0RF_0RE0LD_0LC0LF_0RB1RA_1RB1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_0LE0RD_0RC0RF_0LB1LA_1LB1LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1300_07 : ~halts (TM_from_str "1RB0RD_1LC1LA_1LE1RA_0RB1RF_1LD0LE_1RG1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_1RE1LA_0LB1LF_1RD0RE_1LG1LD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1300_08 : ~halts (TM_from_str "1RB0RD_1RC0LB_0LA0RC_1LE0LD_1LF---_1LG1LA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1300_09 : ~halts (TM_from_str "1RB0RD_1RC0RB_0LD0RC_1LF1LE_1LG1RA_0LE---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1300_10 : ~halts (TM_from_str "1RB0RD_1RC1LG_0LA0RC_1LE---_1LF0LE_0RB0LD_1LB0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1300_11 : ~halts (TM_from_str "1RB0RE_0LB0LC_1RD1LG_1RE1RA_1RF0RB_1LB0RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB0RC_1LD1RG_1LE1LA_1LF0LB_1RB0LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1300_12 : ~halts (TM_from_str "1RB0RE_0LB1RC_0LD---_1RA1LD_1RF1RE_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB1LC_0RD---_1LA1RD_1LF1LE_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1300_13 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RF0LD_0RE0LD_1LB1RG_0RA1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_0LF0RD_0LE0RD_1RB1LG_0LA1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1300_14 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LB_1LF0LG_1RG---_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RB_1RF0RG_1LG---_0LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1300_15 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE0LC_1RA0RF_1LG---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE0RC_1LA0LF_1RG---_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=0001 *)
Lemma bec7_1300_16 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD0LC_1RA0LC_0RF0RE_0LG0RB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD0RC_1LA0RC_0LF0LE_0RG0LB_1LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1300_17 : ~halts (TM_from_str "1RB0RE_1RC---_0LC1LD_1RD1RA_0RF1RG_1LC0RF_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0RC1RD_1LD1LA_0LF1LG_1RC0LF_0RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1300_18 : ~halts (TM_from_str "1RB0RE_1RC---_0RD1RC_1LE1RA_1LF1RD_0RD0LG_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0LD1LC_1RE1LA_1RF1LD_0LD0RG_1LF0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1300_19 : ~halts (TM_from_str "1RB0RE_1RC0RE_1LD1RC_1LA0LD_1RF0LB_1RB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LE_1RD1LC_1RA0RD_1LF0RB_1LB0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1300_20 : ~halts (TM_from_str "1RB0RE_1RC1LA_0RD0RG_1LA---_1LF1RE_0LA0LF_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RA_0LD0LG_1RA---_1RF1LE_0RA0RF_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1300_21 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LC0LD_1RA1LD_1RF1RE_1LC0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_0RC0RD_1LA1RD_1LF1LE_1RC0LF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1300_22 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1RC_0RE0LD_1LC1RA_1RC0RG_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RD1LC_0LE0RD_1RC1LA_1LC0LG_0LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=01 d1=01 *)
Lemma bec7_1300_23 : ~halts (TM_from_str "1RB0RF_0LC0RA_---1RD_1LE0LE_1RA0LD_1RG0LB_1RE1LB") c0.
Proof. solve_bec7_vm 1000%N 4%nat D F F [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1300_24 : ~halts (TM_from_str "1RB0RF_0LC0RD_1RD0LB_1LE1RD_0RA0LE_1RG---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LD_1LD0RB_1RE1LD_0LA0RE_1LG---_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
