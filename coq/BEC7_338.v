(* BEC7_338.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 338) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_338_00 : ~halts (TM_from_str "1RB---_0LC0RD_1RE1RD_0RC---_1LF1RE_0LG0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1LE1LD_0LC---_1RF1LE_0RG0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_338_01 : ~halts (TM_from_str "1RB---_0LC1RB_1RF1RD_1LE0RD_0LE1LC_1RB1RG_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_1LF1LD_1RE0LD_0RE1RC_1LB1LG_0LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_338_02 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RG_1LE1RD_0LF0LE_0RA0LB_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LG_1RE1LD_0RF0RE_0LA0RB_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_338_03 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RA_0RE1LE_1RF0RC_1LG1RE_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LA_0LE1RE_1LF0LC_1RG1LE_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_338_04 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RB_0LD0LE_1RA0LF_1RG1RC_1RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LB_0RD0RE_1LA0RF_1LG1LC_1LF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_338_05 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RC_0LD1RE_0LF0RG_1LA1LE_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LC_0RD1LE_0RF0LG_1RA1RE_1RB1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=0010 *)
Lemma bec7_338_06 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1RA_0RE0RA_0LF1RG_1LG0LE_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1LD1LA_0LE0LA_0RF1LG_1RG0RE_0LD0RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B F F (@nil Sym) (@nil Sym) [0;0;1;0] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_338_07 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RC_0LD1RE_1LF1LA_1LG1LE_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD0LC_0RD1LE_1RF1RA_1RG1RE_0LE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_338_08 : ~halts (TM_from_str "1RB---_1LC0LE_1RD1RC_1LB1RF_0RF1LB_1LG0RE_0LA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_338_09 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1RB_0RF1RG_1LD1RF_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1LB_0LF1LG_1RD1LF_0LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_338_10 : ~halts (TM_from_str "1RB---_1LC1LE_1RD0LC_0RD0RE_1LF1RE_1LA0LG_1LC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_338_11 : ~halts (TM_from_str "1RB---_1LC1RA_0RD0LC_1LB1RE_1RG1RF_0RG0RD_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LD0RC_1RB1LE_1LG1LF_0LG0LD_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_338_12 : ~halts (TM_from_str "1RB---_1LC1RA_0RF1RD_1LE1RD_1LC0LE_0RG1RC_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LF1LD_1RE1LD_1RC0RE_0LG1LC_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_338_13 : ~halts (TM_from_str "1RB---_1LC1RB_0LC1LD_1RE1RG_0RB0RF_0LD1RA_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RC1RD_1LE1LG_0LB0LF_0RD1LA_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_338_14 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RB_0RF1RA_1LG1RF_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0LB_0LF1LA_1RG1LF_1LF0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_338_15 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_0RA1RF_0RE0RG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_0LA1LF_0LE0LG_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_338_16 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE0RF_0LC1RD_0RG0LB_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE0LF_0RC1LD_0LG0RB_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_338_17 : ~halts (TM_from_str "1RB---_1LC1RB_1RF1RD_1LE0RD_0LE0LC_0RB1RG_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LF1LD_1RE0LD_0RE0RC_0LB1LG_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_338_18 : ~halts (TM_from_str "1RB---_1LC1RD_0RC1RB_1LE1RF_0LA1LE_1RC0LG_0LF1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_338_19 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RE_0LB1LB_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_338_20 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_1LE1RD_0RF0LE_0LD1RG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_1RE1LD_0LF0RE_0RD1LG_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_338_21 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RB_0LE1RF_0RF0LE_0LG1RA_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LB_0RE1LF_0LF0RE_0RG1LA_1RE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_338_22 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_0RE0LD_1LC1RE_1LB1RA_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_0LE0RD_1RC1LE_1RB1LA_0LF0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_338_23 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RB_0RF0LE_1LD0LD_1RC1RA_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LB_0LF0RE_1RD0RD_1LC1LA_0RD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_338_24 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF1LE_1LG0LF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
