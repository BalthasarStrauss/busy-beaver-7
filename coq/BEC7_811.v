(* BEC7_811.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 811) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_811_00 : ~halts (TM_from_str "1RB---_0LC0LA_0LD1LC_1RE1LE_1RF1LG_1LC0RF_1RC0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=4 qL=- d1=0110 *)
Lemma bec7_811_01 : ~halts (TM_from_str "1RB---_0LC0LA_0LF1LD_0LE1LB_1RF1LG_0RG0RF_0LA0RE") c0.
Proof. solve_becpos7_vm 1000%N 4%nat D G (@nil Sym) (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_811_02 : ~halts (TM_from_str "1RB---_0LC0RA_0RG1RD_1RE0RB_1LF1RE_1LC0LF_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LA_0LG1LD_1LE0LB_1RF1LE_1RC0RF_0RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_811_03 : ~halts (TM_from_str "1RB---_0LC0RB_0RG1LD_1LE0LF_1RC1RG_1LG0LA_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_811_04 : ~halts (TM_from_str "1RB---_0LC1LB_1RE0LD_1LA0LG_1RF1LG_0RA0RF_0RD0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_811_05 : ~halts (TM_from_str "1RB---_0LC1RB_1RF0RD_1LE1RD_1LC0LE_1LB1RG_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_1LF0LD_1RE1LD_1RC0RE_1RB1LG_0LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_811_06 : ~halts (TM_from_str "1RB---_0LC1RG_1LF1LD_1RC0LE_0LC0LD_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G A [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_811_07 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RE_1RE1LA_1RC0RE_1LG0LF_1LB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G E C [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=011 *)
Lemma bec7_811_08 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LD_1LE0LC_1LA1LC_0RG1LA_1RB0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_811_09 : ~halts (TM_from_str "1RB---_0RC1LC_1RD0RG_1LE1RD_0LF0LE_0RG0LD_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1LD0LG_1RE1LD_0RF0RE_0LG0RD_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_811_10 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RD_1LE0RF_0LF0LE_0RA1RA_0LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0RD0LD_1RE0LF_0RF0RE_0LA1LA_0RF1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_811_11 : ~halts (TM_from_str "1RB---_1LC0LE_0LG1LD_1LA1LF_1RF1LE_0RB0RF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_811_12 : ~halts (TM_from_str "1RB---_1LC0LG_1RC1LD_0LB0LE_1RF0LE_0RF0RA_0LB0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_811_13 : ~halts (TM_from_str "1RB---_1LC0RA_0RF1RD_0RB1LE_1LF1RE_0RG0LF_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LF1LD_0LB1RE_1RF1LE_0LG0RF_0RE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_811_14 : ~halts (TM_from_str "1RB---_1LC0RC_1RD0LC_0RE1RD_1LB1RF_1RA1RG_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1LD0RC_0LE1LD_1RB1LF_1LA1LG_0RG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_811_15 : ~halts (TM_from_str "1RB---_1LC0RE_0LC0LD_1RD1RB_0RB1RF_0RA1RG_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RC0RD_1LD1LB_0LB1LF_0LA1LG_0LB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_811_16 : ~halts (TM_from_str "1RB---_1LC0RF_0RD0LC_1LE1RB_1LC1RE_1RE0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LD0RC_1RE1LB_1RC1LE_1LE0LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_811_17 : ~halts (TM_from_str "1RB---_1LC0RG_0LC1LD_1RC1LE_1RF1LB_0RA1RF_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RC1RD_1LC1RE_1LF1RB_0LA1LF_0LB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_811_18 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LC1LB_0RB1RF_1RA0RE_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0RC1RB_0LB1LF_1LA0LE_1LB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_811_19 : ~halts (TM_from_str "1RB---_1LC1LB_1LD0LC_1RD1RE_0RE0RF_1LG1RF_1LA0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_811_20 : ~halts (TM_from_str "1RB---_1LC1LF_1LD1RC_0RE0LD_0LF1RF_0RG1RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RD1LC_0LE0RD_0RF1LF_0LG1LG_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_811_21 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_0RA1RF_0RG0RG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_0LA1LF_0LG0LG_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_811_22 : ~halts (TM_from_str "1RB---_1RC0LC_1RD0RA_1LE1RB_1LF0LE_0LG0LB_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_1LD0LA_1RE1LB_1RF0RE_0RG0RB_1LE1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_811_23 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_0RE0LD_0LF0RA_1LG1RD_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_0LE0RD_0RF0LA_1RG1LD_0LF0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_811_24 : ~halts (TM_from_str "1RB---_1RC0RD_1RD1RC_1LE0RG_0LD1LF_1RC0LF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1LD1LC_1RE0LG_0RD1RF_1LC0RF_1LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
