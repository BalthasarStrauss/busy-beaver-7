(* BEC7_1372.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1372) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1372_00 : ~halts (TM_from_str "1RB---_0LC0RB_0RE1LD_1LE0LG_1RF0LB_1RB1LF_0LD0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1372_01 : ~halts (TM_from_str "1RB---_0LC0RD_1LE1RD_1RC0RG_0RG0LF_1LE0LE_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RE1LD_1LC0LG_0LG0RF_1RE0RE_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D F E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1372_02 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0RA_1LE1RD_0LF0LE_0RA0LD_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD0LA_1RE1LD_0RF0RE_0LA0RD_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1372_03 : ~halts (TM_from_str "1RB---_0RC0RA_0LD0RB_0LE0LF_1LA1LC_1LG0LF_1RC0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1372_04 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0RG_1LE1RD_0LF0LE_0RA1LD_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_1LD0LG_1RE1LD_0RF0RE_0LA1RD_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1372_05 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RC_0LD0LE_1RF0LF_1RG1RC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LC_0RD0RE_1LF0RF_1LG1LC_0RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1372_06 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RC_0LD1RE_0LF0RG_1LA1LE_1LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LC_0RD1LE_0RF0LG_1RA1RE_1RG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_1372_07 : ~halts (TM_from_str "1RB---_0RC1RF_0LD0RD_1LE---_1RB0LE_1RB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_0RD0LD_1RE---_1LB0RE_1LB0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1372_08 : ~halts (TM_from_str "1RB---_1LC0RA_0LE1RD_0RG1LE_1LF1RE_0RC0LF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0RE1LD_0LG1RE_1RF1LE_0LC0RF_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1372_09 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_1RF1RG_1RB1RF_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_1LF1LG_1LB1LF_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1372_10 : ~halts (TM_from_str "1RB---_1LC0RC_1LD1RC_0LE0LD_0RF0RG_1RE1RA_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1RD1LC_0RE0RD_0LF0LG_1LE1LA_1RC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1372_11 : ~halts (TM_from_str "1RB---_1LC0RF_0RD0LC_1LE1RB_1LC1RE_1RD0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LD0RC_1RE1LB_1RC1LE_1LD0LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1372_12 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LC1LD_0RB1RF_1RA1RE_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0RC1RD_0LB1LF_1LA1LE_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1372_13 : ~halts (TM_from_str "1RB---_1LC1LD_1LE1LA_1LB0LD_1RF1LE_1RG0RF_1LC0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1372_14 : ~halts (TM_from_str "1RB---_1LC1RA_0LC1LD_1RD1RE_0RA1LF_---0RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RC1RD_1LD1LE_0LA1RF_---0LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1372_15 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_0LE0RB_1RE0RF_1LG1RF_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_0RE0LB_1LE0LF_1RG1LF_0LD0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1372_16 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_0RE0LF_1RD1LA_1RG1RA_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_0LE0RF_1LD1RA_1LG1LA_1LG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=01 *)
Lemma bec7_1372_17 : ~halts (TM_from_str "1RB---_1LC1RA_0RD0LC_0LE0RG_1RF0RE_1LG1LD_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LD0RC_0RE0LG_1LF0LE_1RG1RD_1LE0RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1372_18 : ~halts (TM_from_str "1RB---_1LC1RD_0LG0RD_0RA1LE_1RF0LC_1RC0RE_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0RG0LD_0LA1RE_1LF0RC_1LC0LE_0LE1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1372_19 : ~halts (TM_from_str "1RB---_1LC1RF_1LE0LD_1LE0LG_1RF1LC_1RB0RF_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1372_20 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RB_1RG0LE_0LD1LF_0RD1LD_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LB_1LG0RE_0RD1RF_0LD1RD_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1372_21 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RE_1RE0RA_1LF1RE_0LG0LF_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_0LD0LE_1LE0LA_1RF1LE_0RG0RF_0LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1372_22 : ~halts (TM_from_str "1RB---_1RC0RA_1LC1RD_0RB1LE_1LF1RE_0RG0LF_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RC1LD_0LB1RE_1RF1LE_0LG0RF_0RE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1372_23 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RG_1LE1RD_0RF0LE_0LD1RG_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LG_1RE1LD_0LF0RE_0RD1LG_0LB1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1372_24 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RB_0RE0LD_1LC1RE_1RA0RG_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LB_0LE0RD_1RC1LE_1LA0LG_1RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
