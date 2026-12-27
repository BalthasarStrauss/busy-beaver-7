(* BEC7_597.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 597) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_597_00 : ~halts (TM_from_str "1RB---_0LB0LC_1LD1RD_0RE0LC_1RF1RA_0RG1LC_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1RD1LD_0LE0RC_1LF1LA_0LG1RC_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_597_01 : ~halts (TM_from_str "1RB---_0LC0RA_1LG1RD_1LE1RF_1LF1RE_0RB0LF_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LA_1RG1LD_1RE1LF_1RF1LE_0LB0RF_0LD0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_597_02 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_0LC0LE_1LG0LF_---1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_597_03 : ~halts (TM_from_str "1RB---_0LC0RF_1RE1RD_1RC0LD_0LF0LG_0RG1LD_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1LE1LD_1LC0RD_0RF0RG_0LG1RD_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_597_04 : ~halts (TM_from_str "1RB---_0LC0RG_0LG0LD_0LE1LD_1RF1LE_1RG0RC_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=4 qL=- d1=0110 *)
Lemma bec7_597_05 : ~halts (TM_from_str "1RB---_0LC1RE_0LF1LD_0LE1LB_1RF1LG_0RG0RF_0LA0RE") c0.
Proof. solve_becpos7_vm 1000%N 4%nat D G (@nil Sym) (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_597_06 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LB_1RE0RF_1LC0RG_0LB1RD_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RB_1LE0LF_1RC0LG_0RB1LD_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_597_07 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RG_0LD0LE_1LA1LC_1RF0LG_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LG_0RD0RE_1RA1RC_1LF0RG_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_597_08 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RC_1LB0RC_0RF0LF_0LG0LE_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LC_1RB0LC_0LF0RF_0RG0RE_0LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_597_09 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RC_0LD0LE_1RF1LG_1RB1RG_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LC_0RD0RE_1LF1RG_1LB1LG_0LF0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_597_10 : ~halts (TM_from_str "1RB---_0RC1RD_0RD0RC_1LE0LA_1LF1RE_0RG0LF_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_0LD0LC_1RE0RA_1RF1LE_0LG0RF_0RE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_597_11 : ~halts (TM_from_str "1RB---_1LC0LF_1LA1LD_0LE1RB_0RB1LE_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_597_12 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0RE0LD_0LF1RE_0RG1RF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0LE0RD_0RF1LE_0LG1LF_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_597_13 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LF_1RE1RA_1RG0LF_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RF_1LE1LA_1LG0RF_0LD0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_597_14 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_1RE0LD_1RF1RC_0RG0RA_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_1LE0RD_1LF1LC_0LG0LA_1LG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_597_15 : ~halts (TM_from_str "1RB---_1LC0RD_1RC1LB_1LE1RD_0RA0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1LC1RB_1RE1LD_0LA0LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_597_16 : ~halts (TM_from_str "1RB---_1LC0RF_0RA1LD_1LE1RD_0LC0LE_0LB0RG_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LA1RD_1RE1LD_0RC0RE_0RB0LG_0LF0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_597_17 : ~halts (TM_from_str "1RB---_1LC0RF_0RD1LC_0RE0LE_1RA0RD_0LG0LF_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F E D [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_597_18 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_0RE0LF_1RD1LA_1RG1RA_1RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_0LE0RF_1LD1RA_1LG1LA_1LF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_597_19 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE0RB_0RF1RG_1LD1RF_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE0LB_0LF1LG_1RD1LF_0LB1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_597_20 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE0RF_0RD0LB_1LB0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE0LF_0LD0RB_1RB0LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_597_21 : ~halts (TM_from_str "1RB---_1LC1RA_0RE0LD_1LE0LC_0RF1RG_0LA1RG_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LE0RD_1RE0RC_0LF1LG_0RA1LG_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_597_22 : ~halts (TM_from_str "1RB---_1LC1RB_1RG0LD_1LE1LD_0LF1LA_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_597_23 : ~halts (TM_from_str "1RB---_1LC1RE_1LF1LD_1LA1LC_0LC0RE_1RG0LE_1RB1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_597_24 : ~halts (TM_from_str "1RB---_1LC1RF_0RE0LD_1LB0LD_1RD1RE_1RB1LG_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0LE0RD_1RB0RD_1LD1LE_1LB1RG_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F D D [1] [0] [0;1] [1;1] 5000%N. Qed.
