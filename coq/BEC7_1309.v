(* BEC7_1309.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1309) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1309_00 : ~halts (TM_from_str "1RB---_0LB0LC_0LD1LD_1LE1LA_1RF1LE_0LG0RF_0RE1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1309_01 : ~halts (TM_from_str "1RB---_0LC0LA_1RD1LC_0RE0RD_1LF0LG_1LE1LB_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1309_02 : ~halts (TM_from_str "1RB---_0LC0LD_1LE1LD_0LB0RE_1RF1LG_0RA0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1309_03 : ~halts (TM_from_str "1RB---_0LC0LE_1LF1RD_0LD1LE_0LB0RF_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1309_04 : ~halts (TM_from_str "1RB---_0LC1RB_1LA1LD_0LB0LE_1RF1LE_0RG0RF_1RD0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1309_05 : ~halts (TM_from_str "1RB---_0RC0LC_1RD1LF_0LE0RD_1RB1LA_1LC0LG_0LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1309_06 : ~halts (TM_from_str "1RB---_0RC0LD_1LC1LA_1RE1LD_1RF0RE_0RG0RF_1LG0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1309_07 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RC_0LE0LD_1RF1LE_1RA0RG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LC_0RE0RD_1LF1RE_1LA0LG_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1309_08 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RA_0RE0LC_1RF0RG_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LA_0LE0RC_1LF0LG_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1309_09 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RC_0LD0LE_1LF1RF_0RG0LE_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1RD0LC_0RD0RE_1RF1LF_0LG0RE_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1309_10 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0RD_0LE---_0RG0LF_0LG1LF_1RA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1309_11 : ~halts (TM_from_str "1RB---_0RC1RA_0LC1RD_0LE0RF_1RA1LD_0RG1RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_0RC1LD_0RE0LF_1LA1RD_0LG1LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1309_12 : ~halts (TM_from_str "1RB---_0RC1RE_0RD0RC_1RE1RF_1LF1RD_0RG0LF_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_0LD0LC_1LE1LF_1RF1LD_0LG0RF_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1309_13 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RB_0LE0LG_0LD1RA_1RC1RA_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LB_0RE0RG_0RD1LA_1LC1LA_1LB1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1309_14 : ~halts (TM_from_str "1RB---_1LB0LC_1RD0RC_1LE1RC_1LF0LE_0RF0LG_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_1LD0LC_1RE1LC_1RF0RE_0LF0RG_1LA1RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1309_15 : ~halts (TM_from_str "1RB---_1LC---_1LF0LD_1RE1LD_0RC0RE_0LG0LA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1309_16 : ~halts (TM_from_str "1RB---_1LC0LD_0LA0LD_1RE1LD_1LF0RB_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1309_17 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LD_0LB0RG_1RF1LE_1RB0RF_1RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1309_18 : ~halts (TM_from_str "1RB---_1LC0LG_0LD1LB_1RE0LD_0RE0RF_0LA1RE_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1309_19 : ~halts (TM_from_str "1RB---_1LC0RA_0RE0LD_0LC0LF_1RF0RG_1RE1RA_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LE0RD_0RC0RF_1LF0LG_1LE1LA_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1309_20 : ~halts (TM_from_str "1RB---_1LC0RA_0RG1LD_0RE1RG_1LF1RE_0LC0LF_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LG1RD_0LE1LG_1RF1LE_0RC0RF_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1309_21 : ~halts (TM_from_str "1RB---_1LC0RA_0RG1RD_0RB1RE_1LF1RE_0LC0LF_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LG1LD_0LB1LE_1RF1LE_0RC0RF_1LD0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1309_22 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0LE0LD_1RE0RF_1LD1RG_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0RE0RD_1LE0LF_1RD1LG_0RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1309_23 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_1RE1RB_1LG1RF_0RG1RA_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_1LE1LB_1RG1LF_0LG1LA_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1309_24 : ~halts (TM_from_str "1RB---_1LC0RD_0LE1RD_0LA0RB_1LD0LF_0LG1LF_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
