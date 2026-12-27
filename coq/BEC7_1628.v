(* BEC7_1628.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1628) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1628_00 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LD0LG_---1LE_0LF1LE_1RA0LE_0RE1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1628_01 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD---_1LE0RD_0LE0LF_1RA1LF_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LG_0LD---_1RE0LD_0RE0RF_1LA1RF_1LE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1628_02 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RF1LE_---1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LF1RE_---1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1628_03 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RF1RG_0LA1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LF1LG_0RA1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=11 *)
Lemma bec7_1628_04 : ~halts (TM_from_str "1RB0RC_0LC1RG_1LD0RB_1LE---_0LF0LE_1LA1LF_0RB0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G B [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1628_05 : ~halts (TM_from_str "1RB0RC_0RC0RF_1LC0LD_0LE1LG_1RF1LD_0RB0RA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1628_06 : ~halts (TM_from_str "1RB0RC_1LC---_1RA1RD_0RA1RE_1LF1RE_0RG0LF_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LA1LD_0LA1LE_1RF1LE_0LG0RF_0RE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1628_07 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE1RD_1LB1RF_1RA1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE1LD_1RB1LF_1LA1LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1628_08 : ~halts (TM_from_str "1RB0RC_1LC0RG_0RF0RD_1LE1RD_0LB0LE_1RA1RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_0LF0LD_1RE1LD_0RB0RE_1LA1LC_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1628_09 : ~halts (TM_from_str "1RB0RC_1LC1RB_1LD0LC_0RE1LG_1RF1RD_1RA---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_1RD0RC_0LE1RG_1LF1LD_1LA---_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1628_10 : ~halts (TM_from_str "1RB0RC_1RC---_0RD0RA_0LE0RC_0LF0LB_1RD1LG_1LF0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1628_11 : ~halts (TM_from_str "1RB0RC_1RC1LF_0LD0RA_0LF1LE_1RG1LC_1LB0LE_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1628_12 : ~halts (TM_from_str "1RB0RD_1LC---_1LE1RA_0RB1LG_1LF1RG_0RC0LF_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1RE1LA_0LB1RG_1RF1LG_0LC0RF_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1628_13 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RE0RD_1LB1RD_0LA1RF_0RG1RE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1LE0LD_1RB1LD_0RA1LF_0LG1LE_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1628_14 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RE0LD_0LC0LA_0RF---_1RA0RG_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_0LE0RD_0RC0RA_0LF---_1LA0LG_1RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1628_15 : ~halts (TM_from_str "1RB0RD_1RC---_1LA1RE_1RE1RD_1LF0RE_0LF0LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_1RA1LE_1LE1LD_1RF0LE_0RF0RG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1628_16 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_---1LE_1RC0LE_0RG1RA_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_---1RE_1LC0RE_0LG1LA_1LC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1628_17 : ~halts (TM_from_str "1RB0RE_0LC0LB_1LD1LB_1RE---_1RF1LE_1RG0RF_0LC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1628_18 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0LC_1RE1LC_1RF0RE_1LG1RA_0LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1628_19 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1LD0RF_1RG1RE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1RD0LF_1LG1LE_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1628_20 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1RF_1LE1LG_1RB0LE_---0RD_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1LF_1RE1RG_1LB0RE_---0LD_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1628_21 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LD1LB_0LE---_1RF0LE_0RF1RG_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1628_22 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RF1LD_1RA0LB_0LC0RE_1RE1LF_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1628_23 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RE0LD_0LC1LC_1RF1RG_0RA0RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1LE0RD_0RC1RC_1LF1LG_0LA0LD_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1628_24 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD0LC_1RE0LG_0RF---_0RB1RA_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD0RC_1LE0RG_0LF---_0LB1LA_1RC1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B C C (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.
