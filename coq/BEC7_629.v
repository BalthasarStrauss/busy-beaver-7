(* BEC7_629.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 629) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_629_00 : ~halts (TM_from_str "1RB---_0LC0LD_1RA1LB_1LG0RE_1RF0LE_1LB0RF_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_629_01 : ~halts (TM_from_str "1RB---_0LC0RB_0RD1LD_0LE1LD_1RA0LF_1LB1LG_0RE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_629_02 : ~halts (TM_from_str "1RB---_0LC1RF_0RD0RC_1LE0LG_0LF1LA_1RD1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_629_03 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RD_1LB1RE_0RF1RD_1LD0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LD_1RB1LE_0LF1LD_1RD0LG_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_629_04 : ~halts (TM_from_str "1RB---_0RC0RA_0LD0RB_0LE0LF_1LA1LC_1LG1RC_1RC0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_629_05 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RC_0LE0LD_0RG0LF_1LE1RE_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LC_0RE0RD_0LG0RF_1RE1LE_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_629_06 : ~halts (TM_from_str "1RB---_1LC---_1LD1RC_0LE0LD_1RE0RF_0LG1RF_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC---_1RD1LC_0RE0RD_1LE0LF_0RG1LF_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_629_07 : ~halts (TM_from_str "1RB---_1LC0LA_0RC0RD_1LE1RD_1LB0LF_1LG1LF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_629_08 : ~halts (TM_from_str "1RB---_1LC0LB_1RD0LB_0LF0RE_0RD1LG_1RC0LE_0LC1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B E D [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_629_09 : ~halts (TM_from_str "1RB---_1LC0RE_1LA1LD_1LB0RC_0RG1RF_0LF1RB_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RA1RD_1RB0LC_0LG1LF_0RF1LB_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_629_10 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_1RC0RD_0RB0LF_0LE1LC_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0LD_1LC0LD_0LB0RF_0RE1RC_1LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_629_11 : ~halts (TM_from_str "1RB---_1LC1LE_1RD1LC_1RE0RD_0LB0LF_0LG0RC_0LA1RE") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_629_12 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE0RB_0RF1RG_1LD1RF_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE0LB_0LF1LG_1RD1LF_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_629_13 : ~halts (TM_from_str "1RB---_1LC1RA_0RE0LD_1LE0LC_0RF1RG_0LA1LC_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LE0RD_1RE0RC_0LF1LG_0RA1RC_1LC0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_629_14 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_0LE0RG_1RE0RF_1LD1RG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_0RE0LG_1LE0LF_1RD1LG_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_629_15 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LC_0LE0LG_1RE0RF_1LD1RF_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LD0RC_0RE0RG_1LE0LF_1RD1LF_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_629_16 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LC_0LE0RC_0RF1LD_1RG1RE_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LD0RC_0RE0LC_0LF1RD_1LG1LE_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_629_17 : ~halts (TM_from_str "1RB---_1LC1RC_0RA1RD_1RE0RE_0LF0RC_0RG1LF_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LC_0LA1LD_1LE0LE_0RF0LC_0LG1RF_1LD0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_629_18 : ~halts (TM_from_str "1RB---_1LC1RE_1LF0LD_0RE1LE_0LC0RA_1RG1LC_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_629_19 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RA_1LE1RD_0RF0LE_1RG1LB_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LA_1RE1LD_0LF0RE_1LG1RB_0RB0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_629_20 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RG_1LB1RE_0LF1LE_1LA0LG_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_629_21 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_0RF0LE_1LD0LD_1RC1RA_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LG_0LF0RE_1RD0RD_1LC1LA_1LC0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_629_22 : ~halts (TM_from_str "1RB---_1RC0RD_0RD0RA_1RE0RA_1LF1RD_0LG0LF_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0LD0LA_1LE0LA_1RF1LD_0RG0RF_0LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_629_23 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LF_0RE0LD_1LC1RE_1RA0RG_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RF_0LE0RD_1RC1LE_1LA0LG_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_629_24 : ~halts (TM_from_str "1RB---_1RC1LF_0LD0RG_1LF0LE_0RC1LA_1LB0LC_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
