(* BEC7_990.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 990) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_990_00 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD---_0LE1RD_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD---_0RE1LD_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_990_01 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD---_0LD1RE_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD---_0RD1LE_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_990_02 : ~halts (TM_from_str "1RB1LA_1RC0RF_0RD1LA_1LE---_0LE0LA_1RG1RF_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_0LD1RA_1RE---_0RE0RA_1LG1LF_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_990_03 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD---_1RE1RG_1LF0RE_0LF0LA_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD---_1LE1LG_1RF0LE_0RF0RA_1LE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_990_04 : ~halts (TM_from_str "1RB1LA_1RC1RD_1RD1RG_0RE0RC_1LF0RE_0LF0LA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_1LD1LG_0LE0LC_1RF0LE_0RF0RA_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_990_05 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD1RG_1RE0RF_1LA0RA_0LB1RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD1LG_1LE0LF_1RA0LA_0RB1LD_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_990_06 : ~halts (TM_from_str "1RB1LB_1LA0RC_0LD0RB_1LE0LF_1LA1LC_---1LG_1RF1LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_990_07 : ~halts (TM_from_str "1RB1LB_1RC0LB_0RD1RC_0LE0RG_1RF---_1LA0LA_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_0LD1LC_0RE0LG_1LF---_1RA0RA_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_990_08 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD1LC_0LE0RD_0RC1LA_0LB0LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_990_09 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD---_1LA0LF_0RB1RB_0LG1LF_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_990_10 : ~halts (TM_from_str "1RB1LC_0LB1LA_1RD0LG_0RD1RE_0RF0RE_1LG0LC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB1RA_1LD0RG_0LD1LE_0LF0LE_1RG0RC_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_990_11 : ~halts (TM_from_str "1RB1LC_0LB1LA_1RD1RG_1RF1RE_---0RC_1LB0RD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB1RA_1LD1LG_1LF1LE_---0LC_1RB0LD_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_990_12 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0LG_1RE0RE_0LF0RD_1LA1LF_0LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_990_13 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LE_1RB---_0LF1LE_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_990_14 : ~halts (TM_from_str "1RB1LC_1RC0LE_0LD0RF_1LE0LA_1LB1LE_0RC0RG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_990_15 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LA0LC_1RE---_0LF1LE_1RG0RF_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LD_1RA0RC_1LE---_0RF1RE_1LG0LF_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C A [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_990_16 : ~halts (TM_from_str "1RB1LD_0RC0LC_1RD0LG_1LE0RD_0LB1LF_0RA1LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_990_17 : ~halts (TM_from_str "1RB1LD_1LC0RA_0LF1LD_0LE---_1LB1LE_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_990_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RA0LE_1RB0LF_1LG1LE_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_990_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LD0RC_0RB1LE_0LF1LB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_990_20 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_0LG0LE_1RF0LB_1RC1LF_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_990_21 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_1RC0LD_0RF0LE_1RG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_1LC0RD_0LF0RE_1LG---_1RB1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_990_22 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LG1LA_1RB0RD_1LF0LE_1LC1LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_990_23 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LG1RD_1LA1LD_0LD0LE_0RB0RF_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F B [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_990_24 : ~halts (TM_from_str "1RB1LE_0LC1RG_1LD0RC_1LE---_0LF0LE_1LA1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G B [0] [0] [1;1] [1;1] 5000%N. Qed.
