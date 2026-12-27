(* BEC7_2098.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2098) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_2098_00 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LC0RA_0RB1RF_1LG0RD_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LE0RD_0RC0LA_0LB1LF_1RG0LD_1LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2098_01 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0RD_1RC1LE_1RD0RC_0RB0LG_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF0LD_1LC1RE_1LD0LC_0LB0RG_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2098_02 : ~halts (TM_from_str "1RB---_1LC0RG_1LF1LD_0LE0RA_1LC0LD_1RG1LF_1RE0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2098_03 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LC1LB_0RB1RF_0LC0RD_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0RC1RB_0LB1LF_0RC0LD_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2098_04 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE0LF_0RA0RB_1RF0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE0RF_0LA0LB_1LF0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_2098_05 : ~halts (TM_from_str "1RB---_1LC1RA_0RE0LD_1LE0LC_0RF1RG_0LA1RG_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LE0RD_1RE0RC_0LF1LG_0RA1LG_1LC0RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2098_06 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1RF0RG_0RC0RA_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_1LF0LG_0LC0LA_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2098_07 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0LD_0RF0RF_1RG0LF_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0RD_0LF0LF_1LG0RF_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2098_08 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LC_0LE1LF_0RF1LC_1RA0RG_1RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LD0RC_0RE1RF_0LF1RC_1LA0LG_1LF1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_2098_09 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1RC_0RB0LD_1RA0RF_1LD0RG_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD1LC_0LB0RD_1LA0LF_1RD0LG_0RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_2098_10 : ~halts (TM_from_str "1RB---_1LC1RF_1RD1LC_1RE0RD_0LB0LF_0LG0RC_0LA1LE") c0.
Proof. solve_bec7_vm 1000%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2098_11 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RG_1LC1RB_1LB0LF_1LE0LE_0RC0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat E G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_2098_12 : ~halts (TM_from_str "1RB---_1RC0LG_1RD1LC_0RE0RD_0LF1LC_1LE1LA_1LF1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2098_13 : ~halts (TM_from_str "1RB---_1RC0RB_0LD1RF_0LG1LE_1LD1LB_1RA1RD_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=11 d1=01 *)
Lemma bec7_2098_14 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LG_0LE0LD_1RE0RB_0RG1LA_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RG_0RE0RD_1LE0LB_0LG1RA_0RC1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B D D [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2098_15 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0LC_1LE0LF_1LC1RE_0RA1RG_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0LD0RC_1RE0RF_1RC1LE_0LA1LG_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_2098_16 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RA_1LE0RC_0LE0LF_1RA1RD_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LA_1RE0LC_0RE0RF_1LA1LD_0RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2098_17 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA0LE_1LA1LF_1RF1RG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_2098_18 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1LE0LF_1LA1LF_0LD0RG_1RC0RD") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2098_19 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1LE0LG_1RF0LF_0RD1LF_1LA1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2098_20 : ~halts (TM_from_str "1RB---_1RC1LD_1LD0RC_0LD0LE_1RF1LE_1RA0RG_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RD0LC_0RD0RE_1LF1RE_1LA0LG_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_2098_21 : ~halts (TM_from_str "1RB---_1RC1RA_0LD1RF_0RA1LE_0LF0LE_0RG1RC_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_0RD1LF_0LA1RE_0RF0RE_0LG1LC_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_2098_22 : ~halts (TM_from_str "1RB---_1RC1RD_0RD1RB_0LE0RB_1LF0RE_0RG0LF_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_0LD1LB_0RE0LB_1RF0LE_0LG0RF_0RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2098_23 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RB_1LE1LD_1RB0LG_0LA0RF_0LG1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2098_24 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0RF0LE_0LD1LC_0LA1LG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0LF0RE_0RD1RC_0RA1RG_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
