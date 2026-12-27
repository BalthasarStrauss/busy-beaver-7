(* BEC7_862.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 862) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_862_00 : ~halts (TM_from_str "1RB---_0LC0LD_1LE1LD_0LB0RG_1RF1LE_0RA0RF_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_862_01 : ~halts (TM_from_str "1RB---_0LC0RA_1RF0RD_1LE1RD_1LF0LE_1LC0RG_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LA_1LF0LD_1RE1LD_1RF0RE_1RC0LG_0RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_862_02 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_0LE0LE_1LA1RF_1LG0LF_1RB1LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_862_03 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_1LE0LF_1RC1LF_1RG0LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_862_04 : ~halts (TM_from_str "1RB---_0LC0RG_1LE0LD_0RB1RC_1RD1LF_0LE0LF_0RB0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_862_05 : ~halts (TM_from_str "1RB---_0LC1RD_1LA1LC_1RF1LE_1RF0LE_0RF0RG_1LB1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_862_06 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RG_1RE1RD_1LB0RD_0LB1LE_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LG_1LE1LD_1RB0LD_0RB1RE_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_862_07 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LB_1RE0RF_1LC0RG_0LB0LB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RB_1LE0LF_1RC0LG_0RB0RB_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_862_08 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RA_0RE0RG_0LF1LE_1LB0RB_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD1LA_0LE0LG_0RF1RE_1RB0LB_0RB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_862_09 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RC_0LE0LD_0RG0LF_1LE1RE_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LC_0RE0RD_0LG0RF_1RE1LE_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_862_10 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_0LE1LF_0RA1LC_1LD0RG_0LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_862_11 : ~halts (TM_from_str "1RB---_0RC0RF_1RD1RA_1LE1RD_0LF0LE_0RA0LG_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1LD1LA_1RE1LD_0RF0RE_0LA0RG_1RB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E F [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_862_12 : ~halts (TM_from_str "1RB---_0RC1LC_1RD0RG_1LE1RD_0LF0LE_0RA0LD_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1LD0LG_1RE1LD_0RF0RE_0LA0RD_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_862_13 : ~halts (TM_from_str "1RB---_0RC1LG_0LD0RC_1RE1LF_1RC1LE_0LA0LG_1LD0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_862_14 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RC_0LD0LE_1RF1LF_1RG0LE_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LC_0RD0RE_1LF1RF_1LG0RE_0RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_862_15 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RD_1LE0RF_1LB0LE_1LG1RG_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LD_1RE0LF_1RB0RE_1RG1LG_1RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=0011 *)
Lemma bec7_862_16 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RB_0LE1LC_1LF0LC_1LA1LG_0RC0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat D C B [1] [0] [0;0;1;1] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_862_17 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RD_1RE1LD_1LF0RE_0LF0LG_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0RD0LD_1LE1RD_1RF0LE_0RF0RG_1LA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_862_18 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0RD_0RB0RD_1LA0LG_1RD1LF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_862_19 : ~halts (TM_from_str "1RB---_1LC0RE_1LF1LD_0LE1RG_0RB1RA_0RD0LF_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RF1RD_0RE1LG_0LB1LA_0LD0RF_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_862_20 : ~halts (TM_from_str "1RB---_1LC0RE_1RB1LD_1LB0LC_1RA0RF_0LC1RG_1RF1RE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat B E (@nil Sym) (@nil Sym) [1;1;0] [0;1;0] [1;1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_862_21 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LC0RB_1LB1RF_0RD1RD_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LE0RD_0RC0LB_1RB1LF_0LD1LD_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_862_22 : ~halts (TM_from_str "1RB---_1LC1LG_---1LD_0LE1LA_1RF1LE_0RF1RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_862_23 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_0LE0LE_1RE0RF_0RB1RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_0RE0RE_1LE0LF_0LB1LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_862_24 : ~halts (TM_from_str "1RB---_1LC1RD_1LD0LB_1RE1LD_0LF0RE_0RD1LG_0LC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.
