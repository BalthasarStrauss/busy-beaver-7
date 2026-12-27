(* BEC7_779.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 779) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_779_00 : ~halts (TM_from_str "1RB---_0LB0RC_1RD0RC_1LE0LF_1LG1LF_0LD0RA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_779_01 : ~halts (TM_from_str "1RB---_0LC0RG_0LE1LD_1LB1RG_1LF1LE_1RD0LC_0RA0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_779_02 : ~halts (TM_from_str "1RB---_0LC1RD_1LA1LC_0RG1LE_1RF0LE_0RF0RG_1LB1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_779_03 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RB_0RE1LE_1LA1LF_0LF0LG_1RG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LB_0LE1RE_1RA1RF_0RF0RG_1LG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_779_04 : ~halts (TM_from_str "1RB---_0RC1RD_0RD0RC_1LE1RD_1LA0LF_0LG1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_779_05 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RB_0LE0RF_1RE0LD_1LC1RB_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LB_0RE0LF_1LE0RD_1RC1LB_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_779_06 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RG_1LE0LB_1RA0LF_0LE1RD_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LG_1RE0RB_1LA0RF_0RE1LD_0LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_779_07 : ~halts (TM_from_str "1RB---_1LC0LC_1RD1LB_1RE0RD_1LF0RG_1LG1LF_0LC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_779_08 : ~halts (TM_from_str "1RB---_1LC0LG_0RF1RD_1LE1RD_1LC0LE_0RA1RF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0LF1LD_1RE1LD_1RC0RE_0LA1LF_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_779_09 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_1LE0LD_1RF0LF_1LE0RG_1RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_1RE0RD_1LF0RF_1RE0LG_1LG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_779_10 : ~halts (TM_from_str "1RB---_1LC0RA_1RG1LD_1RE0LF_1LF1RE_0RC0LF_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LG1RD_1LE0RF_1RF1LE_0LC0RF_0LB0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_779_11 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1LE1RB_0RF1RB_1RG1RE_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1RE1LB_0LF1LB_1LG1LE_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_779_12 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1LD_1LA0LG_1RF0LE_0RF0RB_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_779_13 : ~halts (TM_from_str "1RB---_1LC1RA_0RA1LD_1RE0RF_0LC1RC_1LG0RF_0LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LA1RD_1LE0LF_0RC1LC_1RG0LF_0RG1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_779_14 : ~halts (TM_from_str "1RB---_1LC1RA_0RD1RD_1LE0RD_0LE1RF_0LG0RC_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LD1LD_1RE0LD_0RE1LF_0RG0LC_1RA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_779_15 : ~halts (TM_from_str "1RB---_1LC1RA_1LD0LC_1LE0RF_0RD0RG_1RA1RE_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RD0RC_1RE0LF_0LD0LG_1LA1LE_1LD0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_779_16 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_0RF0LD_1RA0RG_1RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_0LF0RD_1LA0LG_1LF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_779_17 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE1LD_0RG0RF_0LD0RG_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE1RD_0LG0LF_0RD0LG_1LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_779_18 : ~halts (TM_from_str "1RB---_1LC1RE_0LE1LD_0LC0LE_1RA1LF_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_779_19 : ~halts (TM_from_str "1RB---_1LC1RE_0LF1LD_1LA1LD_0RC0RE_1LB0LG_1LE1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_779_20 : ~halts (TM_from_str "1RB---_1LC1RE_1RD1LC_0RE0RD_1LF0LC_0LG0RE_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_779_21 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RD_1LB0RD_1LA1LF_1LG0RG_0LC1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=11 *)
Lemma bec7_779_22 : ~halts (TM_from_str "1RB---_1RC0LE_1LC1RD_1LB0RD_1LA1LF_1LG0LC_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_779_23 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RC_1LE0LD_0RE1RF_0RA1LC_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD1LC_1RE0RD_0LE1LF_0LA1RC_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=11 *)
Lemma bec7_779_24 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RF_1RB1LE_0LE1LD_1RG0RF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0LF_1LB1RE_0RE1RD_1LG0LF_1LA0RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E E [0] [0] [1;1] [0;0] 5000%N. Qed.
