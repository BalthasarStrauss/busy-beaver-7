(* BEC7_1718.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1718) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1718_00 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE1RE_0RB1LE_1RC---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1718_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RE0LD_0LC0LE_1LF1RG_---1LC_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LE0RD_0RC0RE_1RF1LG_---1RC_1RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1718_02 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE0LD_1LE0LF_1RA1LC_0LE1LG_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1718_03 : ~halts (TM_from_str "1RB0RA_1LC1LG_0RE1LD_0LB0LE_1RA0LF_0LE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1718_04 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RD0LC_0RE1RE_1LG1RF_1RC---_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LD0RC_0LE1LE_1RG1LF_1LC---_0RB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1718_05 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_1LE1LB_0RF1LG_1RA1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_1RE1RB_0LF1RG_1LA1LF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_1718_06 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD1LC_0LE---_1LF0LE_1LG1LE_0RB1LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat F A B [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1718_07 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD---_1RE1LD_1LG1LF_1LE0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=10 d1=10 *)
Lemma bec7_1718_08 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RG_0RF1LE_1LD0LE_1LA0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD0LG_0LF1RE_1RD0RE_1RA0LC_0RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1718_09 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD0LA_1LE1RC_1RB0LF_1LD0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0LG_1LD0RA_1RE1LC_1LB0RF_1RD0RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1718_10 : ~halts (TM_from_str "1RB0RB_1RC0RB_0LD0LA_0LE1LD_1RF0LG_1RB1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1718_11 : ~halts (TM_from_str "1RB0RC_0LA---_0RD1RC_1LE1RD_0LF0LE_1RG1LF_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0LD1LC_1RE1LD_0RF0RE_1LG1RF_0LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1718_12 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0RG_1LE1RD_0RF0LE_1LD1RA_1RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD0LG_1RE1LD_0LF0RE_1RD1LA_1LF1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1718_13 : ~halts (TM_from_str "1RB0RC_1LA1RD_0RA1LB_---1RE_1RB0LF_1RC1LG_0LF1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1718_14 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF0RG_0LA1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF0LG_0RA1LF_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1718_15 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD0RG_1LE1RD_0RF0LE_1LD1RA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD0LG_1RE1LD_0LF0RE_1RD1LA_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1718_16 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RD0LC_0LB1RE_0RF---_1RG1LG_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LD0RC_0RB1LE_0LF---_1LG1RG_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1718_17 : ~halts (TM_from_str "1RB0RC_1LC1RC_1LE1LD_0LB0RF_0RD0LG_1RD1RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LC_1RE1RD_0RB0LF_0LD0RG_1LD1LA_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1718_18 : ~halts (TM_from_str "1RB0RC_1RC0LD_0LD0RA_1LF0LE_1LG0RC_0LB---_1RC1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1718_19 : ~halts (TM_from_str "1RB0RC_1RC0RE_0RD1RG_1LA1RD_1LF1RE_0LB0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LE_0LD1LG_1RA1LD_1RF1LE_0RB0RF_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1718_20 : ~halts (TM_from_str "1RB0RC_1RC1LF_1LD0RA_1RF0LE_---1LC_1LB0LG_0RD0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1718_21 : ~halts (TM_from_str "1RB0RC_1RC1RA_0RD1RC_1RE---_1LF1RE_0LG0LF_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LA_0LD1LC_1LE---_1RF1LE_0RG0RF_1LB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1718_22 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RG_1LE0RE_1RF0LE_0LB1LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LG_1RE0LE_1LF0RE_0RB1RB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1718_23 : ~halts (TM_from_str "1RB0RD_1RC0LD_1RD---_1RE1RD_1LF0RE_0LF0LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RD_1LD---_1LE1LD_1RF0LE_0RF0RG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1718_24 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD---_1LF1RB_1RD0RB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LE_1RD---_1RF1LB_1LD0LB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
