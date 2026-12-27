(* BEC7_738.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 738) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_738_00 : ~halts (TM_from_str "1RB---_1LC1LD_1LD0LB_0LE0RB_1RF0LD_0RF1RG_1LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_738_01 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1RC_0RE0LD_0LC1RF_0RG0RA_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RD1LC_0LE0RD_0RC1LF_0LG0LA_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_738_02 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RB_0RF1RG_1LD1RF_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0LB_0LF1LG_1RD1LF_0LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_738_03 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_0RA1RF_0RG0LE_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_0LA1LF_0LG0RE_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_738_04 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_0LC0RF_1RA0RG_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_0RC0LF_1LA0LG_0RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_738_05 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_0RF0LD_1RA0RG_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_0LF0RD_1LA0LG_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_738_06 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE1LB_1RA0RF_0LG0RC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE1RB_1LA0LF_0RG0LC_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_738_07 : ~halts (TM_from_str "1RB---_1LC1RB_1RF1RD_1LE0RD_0LE0LC_0RB0RG_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LF1LD_1RE0LD_0RE0RC_0LB0LG_0RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_738_08 : ~halts (TM_from_str "1RB---_1LC1RD_0LF1LD_0RB0RE_0RB0RA_1LG0LC_0RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0RF1RD_0LB0LE_0LB0LA_1RG0RC_0LE0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F C [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_738_09 : ~halts (TM_from_str "1RB---_1LC1RE_0LC1LD_1RE1RF_1RB1RF_0RA1LG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RC1RD_1LE1LF_1LB1LF_0LA1RG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_738_10 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1LA0LC_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_738_11 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1RC_0RB0LD_0LD0RF_1RG0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD1LC_0LB0RD_0RD0LF_1LG0LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_738_12 : ~halts (TM_from_str "1RB---_1LC1RF_0RB0LD_1LE0LD_1LB0RC_1RB0RG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0LB0RD_1RE0RD_1RB0LC_1LB0LG_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_738_13 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_1RC1RD_0RB0LF_0LE1LC_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RE0LD_1LC1LD_0LB0RF_0RE1RC_1LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_738_14 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RD_0LF1RE_0RB1LF_1LG1RF_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LD_0RF1LE_0LB1RF_1RG1LF_0LD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_738_15 : ~halts (TM_from_str "1RB---_1RC0RB_0LD0LG_1RA0LE_0RD0LF_1LG1LF_0RC0RE") c0.
Proof. solve_bec7_vm 1000%N 4%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_738_16 : ~halts (TM_from_str "1RB---_1RC0RC_0RD0RG_1LE1RE_1LF1RB_1RC0LF_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_0LD0LG_1RE1LE_1RF1LB_1LC0RF_1LA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_738_17 : ~halts (TM_from_str "1RB---_1RC0RC_0RD1RA_1RE0LB_1LF1RD_0RB0LG_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_0LD1LA_1LE0RB_1RF1LD_0LB0RG_1RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_738_18 : ~halts (TM_from_str "1RB---_1RC0RE_0RD0LF_1LA0RC_0RF1RC_1LG0RF_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0LD0RF_1RA0LC_0LF1LC_1RG0LF_0RG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_738_19 : ~halts (TM_from_str "1RB---_1RC0RG_0LC1LD_1LF0RE_1RD0RE_0RB0LG_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RC1RD_1RF0LE_1LD0LE_0LB0RG_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_738_20 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RF_0LD0LE_1RA1RF_1LD0RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LF_0RD0RE_1LA1LF_1RD0LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_738_21 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1RE1RD_0LF1LE_1LA1LG_1RD0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_738_22 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LD1LE_0LF0RB_1LB0LG_1LF1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_738_23 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1LE0LF_1LA1LF_0LD0LG_1RA1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_738_24 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1RE0LC_0LF0LC_1LA1LG_0LF0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.
