(* BEC7_2016.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2016) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2016_00 : ~halts (TM_from_str "1RB---_0LC0RD_1LG1LA_1LE0LC_1RF1LE_1RG0RF_1LD0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2016_01 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RD_1RE0LD_0RF1RE_1LC0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1RD1LD_1LE0RD_0LF1LE_1RC0LG_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2016_02 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RC_0LD1RE_1LF1LA_1RF1LE_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LC_0RD1LE_1RF1RA_1LF1RE_1RB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_2016_03 : ~halts (TM_from_str "1RB---_0RC1LD_0LD0LA_1RE0LC_1RF1LE_0LG0RF_0RE1LB") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=11 *)
Lemma bec7_2016_04 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0RB_1LE1LD_0LG0LF_1RC1LE_1RF0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C [1;1] [1;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_2016_05 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RD_1LE---_0LF0LE_0RA1RA_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0RD0LD_1RE---_0RF0RE_0LA1LA_0RF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_2016_06 : ~halts (TM_from_str "1RB---_1LC0LA_1RF1RD_1RG1LE_1LD0LF_1LE0LB_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2016_07 : ~halts (TM_from_str "1RB---_1LC0LD_1LF1RD_0RE1RD_1LC0RG_1RD0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_1RF1LD_0LE1LD_1RC0LG_1LD0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2016_08 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LA_0LB1LB_1RF1LE_1RG0RF_1LC0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2016_09 : ~halts (TM_from_str "1RB---_1LC0LE_0RD1RC_1LE0RG_1LF1RC_1RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0LD1LC_1RE0LG_1RF1LC_1LC0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2016_10 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0RD_0RB0RD_1LA0LG_1RD1LF_0RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2016_11 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_0RE1LF_0RG1RD_0RE1LA_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_0LE1RF_0LG1LD_0LE1RA_0RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2016_12 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_1RE1RB_1RG1RF_0RG1RA_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_1LE1LB_1LG1LF_0LG1LA_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_2016_13 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RA0LE_1LF0LF_1RG0RA_1RB0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2016_14 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RA0LE_1LF0RE_1LG0LA_0RF0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2016_15 : ~halts (TM_from_str "1RB---_1LC0RF_1LC1LD_1RE0LD_0RE1RF_0LG0RB_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2016_16 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_0LC1LB_0LF1RG_1RB1RA_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LE0RD_0RC1RB_0RF1LG_1LB1LA_0RD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_2016_17 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LB_0RE0LD_0LF1RF_0RB1RF_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RB_0LE0RD_0RF1LF_0LB1LF_0RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2016_18 : ~halts (TM_from_str "1RB---_1LC1LD_1LA0LB_0RC1RE_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2016_19 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0RC_0LE0LG_1LA1LD_1RC1LF_0LE0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2016_20 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_0LE0RB_1RE0RF_0RB0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_0RE0LB_1LE0LF_0LB0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_2016_21 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE1LG_1RF1RD_1RA0RC_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE1RG_1LF1LD_1LA0LC_1RC0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2016_22 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE1RG_0RF1RE_1RA0RG_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE1LG_0LF1LE_1LA0LG_1LF0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2016_23 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LC_0LE0RG_1RF1LE_0RG0RD_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LD0RC_0RE0LG_1LF1RE_0LG0LD_1LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2016_24 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_1RC1RD_0RB0LF_0LE1LC_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RE0LD_1LC1LD_0LB0RF_0RE1RC_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
