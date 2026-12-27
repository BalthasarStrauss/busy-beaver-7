(* BEC7_034.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 34) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_034_00 : ~halts (TM_from_str "1RB---_0LC1LF_1RD1LC_0RE0RD_1LB1RE_1RE0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_034_01 : ~halts (TM_from_str "1RB---_0RC0LC_1RD1LE_1LE0RD_0LB1LF_0RG0LG_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_034_02 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1LC_1LE0LF_0LC1RE_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_034_03 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0RA_1LE0RD_0LE0LF_1RF0RG_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_1LD0LA_1RE0LD_0RE0RF_1LF0LG_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_034_04 : ~halts (TM_from_str "1RB---_1LC0LE_1LA1LD_1LC0LB_1RF0LE_0RF0RG_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=11 *)
Lemma bec7_034_05 : ~halts (TM_from_str "1RB---_1LC1LB_1RE1LD_0LB0LD_0LA1RF_0RG0RF_0LE1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat B F G [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_034_06 : ~halts (TM_from_str "1RB---_1LC1LG_1LD1RC_0LE0LD_0RF1RB_1RG1RA_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RD1LC_0RE0RD_0LF1LB_1LG1LA_0LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_034_07 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_0LE1LD_1RE0RF_0RB0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_0RE1RD_1LE0LF_0LB0LG_1LF1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_034_08 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB0LE_1RF0RB_1RG0LG_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB0RE_1LF0LB_1LG0RG_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_034_09 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RC_1RG1RE_1LF0RE_0LF0LD_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LC_1LG1LE_1RF0LE_0RF0RD_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_034_10 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_1LE1RD_0RF0LE_0LD1RG_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_1RE1LD_0LF0RE_0RD1LG_0LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_034_11 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RB_0LE1RD_1LF0RB_0RG0LF_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0LD1LB_0RE1LD_1RF0LB_0LG0RF_0RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_034_12 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RC_1LE0RE_1LF0LG_1RC0LF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LC_1RE0LE_1RF0RG_1LC0RF_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_034_13 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB0LE_1RF0RE_1LG0LF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_034_14 : ~halts (TM_from_str "1RB0LA_0LC0RB_0RD0LD_1LE1LA_1LF---_0LG0LC_0RA1RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_034_15 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LA1RC_0LE0LD_0LF1LF_1RF0LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RD_1RA1LC_0RE0RD_0RF1RF_1LF0RG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_034_16 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0RG_1LF---_1RC0LF_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_0RD1LE_1RA0LG_1RF---_1LC0RF_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_034_17 : ~halts (TM_from_str "1RB0LA_1LC---_0RD0LC_1RE0RF_1RF1RC_1LA1RG_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_0LD0RC_1LE0LF_1LF1LC_1RA1LG_1LF1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_034_18 : ~halts (TM_from_str "1RB0LA_1RC0RB_0LD0LB_0LF1LE_1LD1LF_0RA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_034_19 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RD0LB_1RE---_1RF1RG_1LA0RE_1RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RF_1LD0RB_1LE---_1LF1LG_1RA0LE_1LF1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_034_20 : ~halts (TM_from_str "1RB0LB_1RC1LA_0LC0RD_1RE1RG_1LB1RF_1LC0RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_0RC0LD_1LE1LG_1RB1LF_1RC0LF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_034_21 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC0LA_1LE1RE_1LA---_1RG0LF_0RG1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_034_22 : ~halts (TM_from_str "1RB0LE_0RC0RD_1RD0RF_0RE1RG_1LF0LA_1LA0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1LD0LF_0LE1LG_1RF0RA_1RA0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_034_23 : ~halts (TM_from_str "1RB0LE_1LC0RB_1LD1LC_1RA0RA_0LG0RF_0LD---_0LF0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_034_24 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0LF_1LA0RC_0LF1LD_0RB0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0RF_1RA0LC_0RF1RD_0LB0RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
