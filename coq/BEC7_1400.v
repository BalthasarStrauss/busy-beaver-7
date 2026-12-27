(* BEC7_1400.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1400) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1400_00 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD1RG_1LE0LE_1RF1LD_---1LC_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1400_01 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0RD_1RE1RD_1LF0RE_0LF0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1LD0LD_1LE1LD_1RF0LE_0RF0RG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1400_02 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0RG_0RE0LB_1LF0RE_0LF1LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1LD0LG_0LE0RB_1RF0LE_0RF1RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1400_03 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD1RG_1LE1RD_0LA0LE_---0RG_0RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD1LG_1RE1LD_0RA0RE_---0LG_0LD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1400_04 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD---_0LE0LD_0RF1RA_1LD1RF_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_0LD---_0RE0RD_0LF1LA_1RD1LF_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1400_05 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD1RC_1LE0RC_0RG0LF_0LE1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_1LD1LC_1RE0LC_0LG0RF_0RE1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1400_06 : ~halts (TM_from_str "1RB1LB_0RC0LB_1LD1RE_1LB1RD_0RF0LA_1RC0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RB_1RD1LE_1RB1LD_0LF0RA_1LC0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1400_07 : ~halts (TM_from_str "1RB1LB_1LA0RC_0LD0RB_1LE0LF_1RF1LC_---1LG_1LD0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1400_08 : ~halts (TM_from_str "1RB1LB_1LC---_0LE1LD_0RA0LB_1RF0LE_0RF0RG_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1400_09 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RE0LD_0LC1LB_1RB1LF_0RG1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_1LE0RD_0RC1RB_1LB1RF_0LG1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1400_10 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LF_0RG0RE_1RB0RA_1RB0LC_0RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1400_11 : ~halts (TM_from_str "1RB1LC_0LC1RD_0LC1LA_1RE0RG_0RF1RG_1LC0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LD_0RC1RA_1LE0LG_0LF1LG_1RC0LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1400_12 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0RC_1LB1RC_0RG1LF_1LE0LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1LD0LC_1RB1LC_0LG1RF_1RE0RF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1400_13 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0LD_0LE1LD_1RF0LE_0RF1RB_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1400_14 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1LE_0LA1LE_0LG1RF_1RB1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1400_15 : ~halts (TM_from_str "1RB1LC_1RC0RC_1LD0LF_0LE0LD_1RE0RB_1RG1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LC_1RD0RF_0RE0RD_1LE0LB_1LG1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1400_16 : ~halts (TM_from_str "1RB1LD_0LC---_0LC0LD_1RE1RG_0RF1RA_1LD1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC---_0RC0RD_1LE1LG_0LF1LA_1RD1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1400_17 : ~halts (TM_from_str "1RB1LD_0LC0RF_1RE1RD_1RC0LD_0LA1LB_0RG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1LE1LD_1LC0RD_0RA1RB_0LG1LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1400_18 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RE1RD_1LA0RC_0RF---_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LB_1LE1LD_1RA0LC_0LF---_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1400_19 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA0LE_---0RF_1RG0LD_0LF0LE") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1400_20 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA0LE_---0RF_1RG1RG_0LC1LE") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1400_21 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD0RB_0LD0LE_1RA1LF_1LG---_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_1RD0LB_0RD0RE_1LA1RF_1RG---_0RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1400_22 : ~halts (TM_from_str "1RB1LD_1LC0LB_0RE1RA_1LB1RD_0RG1RF_0RE---_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RB_0LE1LA_1RB1LD_0LG1LF_0LE---_0RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1400_23 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RG_---1LE_1LA1LA_1LB0LF_0RC0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1400_24 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LE0RD_1LF0LG_1RB1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
