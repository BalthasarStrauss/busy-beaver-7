(* BEC7_1873.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1873) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1873_00 : ~halts (TM_from_str "1RB---_1LC1LE_0LD0LC_0RE1LE_1RF1RG_0RE0RG_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RD0RC_0LE1RE_1LF1LG_0LE0LG_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1873_01 : ~halts (TM_from_str "1RB---_1LC1LF_1LA1LD_0LE0RF_0RB1LE_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1873_02 : ~halts (TM_from_str "1RB---_1LC1RA_0LC1LD_1RE0RG_0RA0RF_0LD0RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RC1RD_1LE0LG_0LA0LF_0RD0LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1873_03 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_0RE0LF_1RD1LA_1RG1LD_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_0LE0RF_1LD1RA_1LG1RD_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1873_04 : ~halts (TM_from_str "1RB---_1LC1RA_0RA1LD_1RE0RF_---1RC_1LG0RF_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LA1RD_1LE0LF_---1LC_1RG0LF_0RG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1873_05 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_0LF1RG_0RA1RF_0RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_0RF1LG_0LA1LF_0LF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1873_06 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_1RD0RF_1RA0RG_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_1LD0LF_1LA0LG_1LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1873_07 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE0RF_1RG1RF_0RG0LA_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE0LF_1LG1LF_0LG0RA_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1873_08 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LC_0LE0LG_1RG0RF_1LD1RF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LD0RC_0RE0RG_1LG0LF_1RD1LF_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1873_09 : ~halts (TM_from_str "1RB---_1LC1RD_1LA1LC_0RD1RE_1LG1LF_1RD0LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1873_10 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LD_1LE1RD_1RF0LE_0LF0RA_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1LD0RD_1RE1LD_1LF0RE_0RF0LA_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1873_11 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RC_1LE0LG_0LF1LA_1RD1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1873_12 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RC_1LE0LD_0RE1RF_0RA1RC_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD1LC_1RE0RD_0LE1LF_0LA1LC_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1873_13 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_1LE0LD_0RE1RF_0RG0RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_1RE0RD_0LE1LF_0LG0LG_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1873_14 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_1LE1RD_1LF0LE_0RC0LE_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_1RE1LD_1RF0RE_0LC0RE_0LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1873_15 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_1LE1RD_1LF0LE_0RC0RG_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_1RE1LD_1RF0RE_0LC0LG_0LB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1873_16 : ~halts (TM_from_str "1RB---_1RC0RB_0LD0LE_1LG1LC_0LF0RA_1LD1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1873_17 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RC_0LF1RE_0LA1LE_1LF0LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1873_18 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_1LE0LD_1LF1LD_1LG1RF_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LB_1RE0RD_1RF1RD_1RG1LF_0RA0RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1873_19 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1RB_0LE0LG_0RG1LF_1RC0LF_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_1LD1LB_0RE0RG_0LG1RF_1LC0RF_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1873_20 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RB_0LE0LD_1RE0RB_0RG1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LB_0RE0RD_1LE0LB_0LG1RA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1873_21 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RB_0LE0RB_0RF0LG_0LG1RA_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LB_0RE0LB_0LF0RG_0RG1LA_1RE0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E G [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1873_22 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RF_0LE1LB_1RA1LF_1RC0LF_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LF_0RE1RB_1LA1RF_1LC0RF_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1873_23 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RF_1LE1RC_0RG0LF_0RB0LE_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LF_1RE1LC_0LG0RF_0LB0RE_0RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1873_24 : ~halts (TM_from_str "1RB---_1RC1RD_1LD1RB_0RE0LD_1LF1RF_1LG0RC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RD1LB_0LE0RD_1RF1LF_1RG0LC_0RA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
