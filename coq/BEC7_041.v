(* BEC7_041.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 41) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_041_00 : ~halts (TM_from_str "1RB0LC_1LA1LG_1RD1LF_1RE1LD_0LC0RE_---0LG_1LD0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_041_01 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0LF_1LE0LD_1RC0LA_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_041_02 : ~halts (TM_from_str "1RB0LD_1LC---_1RD1LB_0RE0RD_0RF0RA_1LF0LG_0LC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_041_03 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LD0LC_0RE1LF_0RF---_1LC1RG_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LA_0RD0RC_0LE1RF_0LF---_1RC1LG_0LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_041_04 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LB0RE_0LA1LC_1RC1RF_1RC1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RD_1RB0LE_0RA1RC_1LC1LF_1LC1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_041_05 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RF_1LF1RE_1RD0RE_0RB0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1LF_1RF1LE_1LD0LE_0LB0RF_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_041_06 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RF0LD_1RE1LA_1LA1LF_1RG---_0RA0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat B G G [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_041_07 : ~halts (TM_from_str "1RB0LE_0LC1LE_1LD1RC_1LF1LA_---1LB_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_041_08 : ~halts (TM_from_str "1RB0LE_0LC1RF_---1RD_1LA1LD_0LD1LG_1LA0RF_1RD0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_041_09 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LD0LC_1RE1LG_1RB0RF_1RA---_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RD0RC_1LE1RG_1LB0LF_1LA---_1RE0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_041_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RC_1LA0RC_0LA1LD_1RG0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LC_1RA0LC_0RA1RD_1LG0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_041_11 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA0RE_1RF0LG_0LE---_1LA1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_041_12 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_1LE0LA_0LF0RD_1LA0LG_---1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_041_13 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0RC_0RE0LE_1LF1RC_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_041_14 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RC_0LA---_0RA1LF_1LA0LG_0LF0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_041_15 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RC_1LA0RC_1LF0LC_1LA0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_041_16 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0LE_1LA0RF_0LC1LD_1RD1RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0RE_1RA0LF_0RC1RD_1LD1LC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_041_17 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RA0LD_0RB1LE_1LC0LF_1LA1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_041_18 : ~halts (TM_from_str "1RB0LF_0LC1LA_1RD1LC_0LE0RD_0RC1LA_1LC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_041_19 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD1RA_1LE0LD_1RC1LD_1LA0LF_0RB---") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_041_20 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RD1LA_1RE0RD_1LA1RD_1LC0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_1LD1RA_1LE0LD_1RA1LD_1RC0RG_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_041_21 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA1LD_1RE1LG_0RB1RE_1LA1LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_041_22 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LD0RC_0LE1LD_1RF1LG_1RC0LC_---1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_041_23 : ~halts (TM_from_str "1RB0LF_1RC0RF_1RD---_1RE1RG_1LA0RD_0LA1LE_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1LD---_1LE1LG_1RA0LD_0RA1RE_1LE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_041_24 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RF1LE_1LG0LA_1RC1LA_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.
