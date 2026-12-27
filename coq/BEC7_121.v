(* BEC7_121.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 121) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_121_00 : ~halts (TM_from_str "1RB0RB_1LA1RC_1LD0RC_0LE1LD_0RB0LF_1LG1LA_1RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_121_01 : ~halts (TM_from_str "1RB0RB_1LC0LB_0RE1LD_1LB0RA_1RF1RC_1RG---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RB_0LE1RD_1RB0LA_1LF1LC_1LG---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_121_02 : ~halts (TM_from_str "1RB0RB_1LC0LF_1RD0LC_0RE1RD_1LB1RA_1RG---_0RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RF_1LD0RC_0LE1LD_1RB1LA_1LG---_0LG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_121_03 : ~halts (TM_from_str "1RB0RB_1LC0RE_0LD1LC_1RA0LF_1LC0RB_1LG0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_121_04 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1LA1LE_1RG1RF_1RD0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1RA1RE_1LG1LF_1LD0LE_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_121_05 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RE1LC_0RG0RF_1RE0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1LE1RC_0LG0LF_1LE0LA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_121_06 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LD0LF_0LE1LD_1RF0LD_1RB1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_121_07 : ~halts (TM_from_str "1RB0RB_1RC1LB_0LD0RC_1LF1RE_0RC---_1RA1LG_0LF0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_121_08 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LD0RC_0LD0LE_1RF1LE_1RG1RA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LB_1RD0LC_0RD0RE_1LF1RE_1LG1LA_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_121_09 : ~halts (TM_from_str "1RB0RC_0LC0RB_1RE1LD_0RA0LF_1RB1LE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_121_10 : ~halts (TM_from_str "1RB0RC_1LA0LE_1LE1RD_1RC---_1RF0RA_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RE_1RE1LD_1LC---_1LF0LA_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_121_11 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LE1RD_0RB1RC_0RA0LB_0LG0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LF_1RE1LD_0LB1LC_0LA0RB_0RG0LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_121_12 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RE1LD_1RB0LF_0RF0RG_1LD0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1LE1RD_1LB0RF_0LF0LG_1RD0RD_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_121_13 : ~halts (TM_from_str "1RB0RC_1RC0RD_0LD0LG_1RF1LE_1LD0LC_1LA0RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_121_14 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RF_1LE0LF_1RB0LE_0RG1RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LF_1RE0RF_1LB0RE_0LG1LA_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_121_15 : ~halts (TM_from_str "1RB0RD_0RC1RG_1LD1RF_1LE0RE_1RB0LE_---1RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LG_1RD1LF_1RE0LE_1LB0RE_---1LA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_121_16 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RA1LD_0LC0RG_0RF1RE_1LB1RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_0LA1RD_0RC0LG_0LF1LE_1RB1LE_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_121_17 : ~halts (TM_from_str "1RB0RD_1LC1RC_1RB1RD_0RB1LE_0RG0LF_1RA0LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_1LB1LD_0LB1RE_0LG0RF_1LA0RE_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_121_18 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LA0RD_0RA1LA_1LB0LF_0LG1LC_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat E D A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_121_19 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LA0LC_1LC1RD_1RF1RG_0LA1RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LE_1RA0RC_1RC1LD_1LF1LG_0RA1LF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_121_20 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE0LF_0LF---_1RA1LG_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_121_21 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_---1LE_1RC0LE_1RG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_---1RE_1LC0RE_1LG1LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_121_22 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RE1LF_1RA0RA_1LG0LE_---0LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_121_23 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1LD0RF_1RG1RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1RD0LF_1LG1LE_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_121_24 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RG0RF_1LC1RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LG0LF_1RC1LE_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
