(* BEC7_1191.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1191) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1191_00 : ~halts (TM_from_str "1RB---_1LB1LC_1LD0RD_1RE0LG_0LA0RF_0RE0RB_1LD0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1191_01 : ~halts (TM_from_str "1RB---_1LC0LF_1LA0LD_1RE1LD_1LB0LG_0RE0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1191_02 : ~halts (TM_from_str "1RB---_1LC0LG_1RD1LB_1RE0RD_1RF0RG_0LG1RD_1RA0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat B D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1191_03 : ~halts (TM_from_str "1RB---_1LC0RA_1LF1RD_1LE1RD_0RF0LE_0LD1RG_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RF1LD_1RE1LD_0LF0RE_0RD1LG_0LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1191_04 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_1RC1RF_1RA0RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_1LC1LF_1LA0LG_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1191_05 : ~halts (TM_from_str "1RB---_1LC0RG_0LC1LD_1LE0RC_1RF1LB_0RA1RF_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RC1RD_1RE0LC_1LF1RB_0LA1LF_0LB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1191_06 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LD_0RE0LD_0LB0RF_0RB1RF_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RD_0LE0RD_0RB0LF_0LB1LF_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1191_07 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LC_0RD0RE_1LF1RE_1LG0LB_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1191_08 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_0RE1LE_1RF1RB_0RE0RG_1LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_0LE1RE_1LF1LB_0LE0LG_1RE1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1191_09 : ~halts (TM_from_str "1RB---_1LC1RB_0LC1LD_1RD1RE_0RA0RF_0RG0LF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RC1RD_1LD1LE_0LA0LF_0LG0RF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1191_10 : ~halts (TM_from_str "1RB---_1LC1RB_0LC1LD_1RD1RE_0RA1RF_1LG0LG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RC1RD_1LD1LE_0LA1LF_1RG0RG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1191_11 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_0LB1RE_1LE1RF_1RG0RG_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_0RB1LE_1RE1LF_1LG0LG_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1191_12 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0LD_0RF0RA_1RG0LG_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0RD_0LF0LA_1LG0RG_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1191_13 : ~halts (TM_from_str "1RB---_1LC1RD_1RC1LB_1LE0RD_0RF0RA_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1LC1RB_1RE0LD_0LF0LA_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1191_14 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LB_1LE0LE_0LF1LF_1LA1LE_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1191_15 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RG_0LB0RE_0RA1LF_1LB0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LG_0RB0LE_0LA1RF_1RB0LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1191_16 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RG_1LE1RB_1LB1LF_0LB1LG_0RC1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1191_17 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0LE_0LG1LB_1RF1LE_0RC0RF_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1191_18 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RG_0LE1RE_1LF0LF_1LB0LE_0RC0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1191_19 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RA_1LG0LE_1LD0LF_0LD1RE_1RB1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1191_20 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RC_0LD0LE_1RF1RC_0RG1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LC_0RD0RE_1LF1LC_0LG1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1191_21 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RB_0RE0LD_1LC1RE_0RG0LE_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LB_0LE0RD_1RC1LE_0LG0RE_1RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1191_22 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LC_1RE0LD_0RF1RA_1RF0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RC_1LE0RD_0LF1LA_1LF0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1191_23 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA0LE_1RG1RF_1LG0LF_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1191_24 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF1LE_1LG0LF_1LA0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.
