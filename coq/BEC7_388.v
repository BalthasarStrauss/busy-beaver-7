(* BEC7_388.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 388) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_388_00 : ~halts (TM_from_str "1RB---_0LB0RC_1LD0RG_1RE0LD_0RF1RE_1LC1RG_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1RD0LG_1LE0RD_0LF1LE_1RC1LG_1LA1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_388_01 : ~halts (TM_from_str "1RB---_0LB1LC_1LA0LD_0LE0LG_0RF0RA_1RF0RE_1LD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_388_02 : ~halts (TM_from_str "1RB---_0LB1LC_1RD0LC_0RF0RE_1RA1LF_1RF1RG_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1LD0RC_0LF0LE_1LA1RF_1LF1LG_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_388_03 : ~halts (TM_from_str "1RB---_0LC0LG_1RE0LD_0LC1LC_1RF1LE_0RG0RF_1LA1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_388_04 : ~halts (TM_from_str "1RB---_0LC0RG_0LD1LB_1LE0LC_1LF0RC_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_388_05 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RF_1RE0RA_1LF1RE_0LB0LF_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD1LF_1LE0LA_1RF1LE_0RB0RF_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_388_06 : ~halts (TM_from_str "1RB---_0RC0RB_1LC0LD_1LE1LG_0RF1LD_0LD1LA_0LF0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_388_07 : ~halts (TM_from_str "1RB---_0RC0RD_0RD0LE_1RE1RB_0LF1LG_0RC1LG_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_0LD0RE_1LE1LB_0RF1RG_0LC1RG_1RE1RA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat C E (@nil Sym) (@nil Sym) [1;1;0] [0;1;0] [0;1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_388_08 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0LE_0LE1LC_1RA0LC_1RC0RG_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0RE_0RE1RC_1LA0RC_1LC0LG_1LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_388_09 : ~halts (TM_from_str "1RB---_0RC1RA_0RD0RA_1LE0LF_1LF1RE_1LG0LF_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_0LD0LA_1RE0RF_1RF1LE_1RG0RF_1LC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_388_10 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RD_1LE1RG_0RF0LE_0LA0RA_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LD_1RE1LG_0LF0RE_0RA0LA_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_388_11 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RA_1RF0LE_0RC1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LA_1LF0RE_0LC1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_388_12 : ~halts (TM_from_str "1RB---_0RC1RC_1RD1LC_1LE1LF_0LC1LA_1RG0LF_0RG0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_388_13 : ~halts (TM_from_str "1RB---_0RC1RG_0LC0LD_1RE1LD_1RA0RF_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0RC0RD_1LE1RD_1LA0LF_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_388_14 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LD_0LB0RE_0RE1LF_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_388_15 : ~halts (TM_from_str "1RB---_1LC0LG_1RD1LB_0LC0RE_1RF0RE_1RC1RA_0RE0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_388_16 : ~halts (TM_from_str "1RB---_1LC0RA_1RG1LD_1RE1RG_1LF1RE_0RC0LF_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LG1RD_1LE1LG_1RF1LE_0LC0RF_0LB0RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_388_17 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_0RF0RF_0LG1RF_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_0LF0LF_0RG1LF_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_388_18 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RA0LE_1LF0RE_1LG---_1LC0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_388_19 : ~halts (TM_from_str "1RB---_1LC0RD_0LE1RB_0RB0LA_0LE0LF_1RG1RD_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0RE1LB_0LB0RA_0RE0RF_1LG1LD_1LF0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_388_20 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LC1LB_0RF1RD_0LC0RB_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0RC1RB_0LF1LD_0RC0LB_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_388_21 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1RF0RE_0RD1RC_1LG1LF_0LA1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_388_22 : ~halts (TM_from_str "1RB---_1LC1LF_1LD1LC_0RD0LE_1RA1LG_1RD0LF_0RF1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_388_23 : ~halts (TM_from_str "1RB---_1LC1LG_0RC0RD_1LE1RD_1LB0LF_1LA1LF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_388_24 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_0RE1LE_1RF0LF_1RG0LC_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_0LE1RE_1LF0RF_1LG0RC_0LG1LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
