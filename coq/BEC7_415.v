(* BEC7_415.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 415) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_415_00 : ~halts (TM_from_str "1RB0RA_1RC1RC_1LD0LG_1LF1LE_---0LC_0RC0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_415_01 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD---_1LE1RA_1LF1RE_0RD0LF_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0LG_1RD---_1RE1LA_1RF1LE_0LD0RF_1RD1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_415_02 : ~halts (TM_from_str "1RB0RB_0RC1RF_1RD---_1LE0RD_0LE0LF_0LG1RB_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LF_1LD---_1RE0LD_0RE0RF_0RG1LB_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_415_03 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LD0LF_0LE1LD_1RA0LD_0LA0LG_---1RF") c0.
Proof. solve_bec7_vm 1000%N 4%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_415_04 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD0LF_0RC1LE_0LE0LC_0RA1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD0RF_0LC1RE_0RE0RC_0LA1RG_---0RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E D [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=0001 *)
Lemma bec7_415_05 : ~halts (TM_from_str "1RB0RB_1RC1LF_1RD0RA_1LE1RA_1LB0LE_1LC0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_1LD0LA_1RE1LA_1RB0RE_1RC0RG_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A E E (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_415_06 : ~halts (TM_from_str "1RB0RC_0LA1LF_1LD0RG_1LE1RD_0RB0LE_1RC0RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1RD0LG_1RE1LD_0LB0RE_1LC0LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_415_07 : ~halts (TM_from_str "1RB0RC_0RC1RB_0LD1LD_1RE0LD_1LC0RF_1RG1RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1LB_0RD1RD_1LE0RD_1RC0LF_1LG1LA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_415_08 : ~halts (TM_from_str "1RB0RC_1LC0LG_0RE0LD_0LB0LD_1RA0RF_1RG---_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_0LE0RD_0RB0RD_1LA0LF_1LG---_0LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_415_09 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RD0LC_0LB1RE_0RF---_1RG1LG_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LD0RC_0RB1LE_0LF---_1LG1RG_1LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_415_10 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LD1RC_0RE0LD_1LF1RE_1LA0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1RD1LC_0LE0RD_1RF1LE_1RA0RG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_415_11 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1LF_1LE0RD_0LE0LF_1RA0RG_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_0LD1RF_1RE0LD_0RE0RF_1LA0LG_0RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_415_12 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RA_1LE1RG_1LF1RE_0RD0LF_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1LD1LA_1RE1LG_1RF1LE_0LD0RF_0RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_415_13 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LA1RD_0RE1RD_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LF_1RA1LD_0LE1LD_1RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_415_14 : ~halts (TM_from_str "1RB0RC_1RC1LD_0LD0RA_1LB1LE_0LF0RE_1LG0LD_0LD---") c0.
Proof. solve_bec7_vm 1000%N 4%nat D A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_415_15 : ~halts (TM_from_str "1RB0RC_1RC1LF_0LD0RA_0LF1LE_1LC0RD_1LB0RG_---0LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_415_16 : ~halts (TM_from_str "1RB0RC_1RC1RA_1LD1RC_0RE0LD_1LF1RE_1LA0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LA_1RD1LC_0LE0RD_1RF1LE_1RA0RG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_415_17 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RG_1LE0RE_1RF0LE_0LB1RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LG_1RE0LE_1LF0RE_0RB1LB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_415_18 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RA1LB_1LA0LE_1LD0LD_0RF0RG_1RB---") c0.
Proof. solve_bec7_vm 500%N 4%nat D F B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_415_19 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RA1LB_0LE0RA_1LE0LF_1LB1RD_---0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_415_20 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD1RF_0RA1LE_0LD0LE_0RE0RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD1LF_0LA1RE_0RD0RE_0LE0LA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_415_21 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RG_1RA0RC_1LF0RE_0LF0LD_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1RD1LG_1LA0LC_1RF0LE_0RF0RD_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_415_22 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LC_0LA0LE_1LF0RG_1LC1RF_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1LD0RC_0RA0RE_1RF0LG_1RC1LF_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_415_23 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1LG0RF_---1RE_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1RG0LF_---1LE_0LD1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_415_24 : ~halts (TM_from_str "1RB0RE_1LC0LB_0RD1RC_1LE0RA_1LF0RG_0LB0LF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_0LD1LC_1RE0LA_1RF0LG_0RB0RF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
