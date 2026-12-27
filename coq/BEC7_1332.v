(* BEC7_1332.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1332) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1332_00 : ~halts (TM_from_str "1RB---_1LC1RA_0LC1LD_1RD0LE_1RF1RE_0RA1LG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RC1RD_1LD0RE_1LF1LE_0LA1RG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1332_01 : ~halts (TM_from_str "1RB---_1LC1RA_0LC1LD_1RD1RE_0RA0LF_0RG0RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RC1RD_1LD1LE_0LA0RF_0LG0LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1332_02 : ~halts (TM_from_str "1RB---_1LC1RA_1LF0LD_0LE0LC_1RA1RG_0RE1LC_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RF0RD_0RE0RC_1LA1LG_0LE1RC_1LF0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1332_03 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0LD_1RC0RB_0RA1LF_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1LE0RD_1LC0LB_0LA1RF_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1332_04 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_0LB1RE_0RF---_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_0RB1LE_0LF---_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1332_05 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_---0RF_1RA0RG_1RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_---0LF_1LA0LG_1LF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1332_06 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE0RF_1RA1LF_0RG0LB_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE0LF_1LA1RF_0LG0RB_0RC1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1332_07 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0LD_0RF0RA_1RF0LG_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0RD_0LF0LA_1LF0RG_1LF0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1332_08 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0RG_1RA0RF_1RD0LB_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0LG_1LA0LF_1LD0RB_0LF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1332_09 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1RD_0RB0RD_1LF0LC_0RG0LD_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0RE1LD_0LB0LD_1RF0RC_0LG0RD_0LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E C [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1332_10 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_1LE0LG_1RF1RG_1RA1RE_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_1RE0RG_1LF1LG_1LA1LE_0LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1332_11 : ~halts (TM_from_str "1RB---_1LC1RG_0LC1LD_1RD1RE_0RA1LF_1LC0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0RC1RD_1LD1LE_0LA1RF_1RC0LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1332_12 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RG_1RE1RD_1LB0RD_0LB1LE_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LG_1LE1LD_1RB0LD_0RB1RE_0RA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1332_13 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0RF_1RB1LE_1LA1LC_0RC0RE_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1332_14 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_0LE0LD_0RF0LG_1RE1RG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_0RE0RD_0LF0RG_1LE1LG_0LB0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1332_15 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RG_1LE1RD_1LF0LE_0RC1RG_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LG_1RE1LD_1RF0RE_0LC1LG_0LB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1332_16 : ~halts (TM_from_str "1RB---_1RC0RB_0LD1RF_0LG1LE_1LD0LF_1RA1RD_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1332_17 : ~halts (TM_from_str "1RB---_1RC0RC_0RD0RG_1LE0RE_1LF0LG_1RC0LF_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_0LD0LG_1RE0LE_1RF0RG_1LC0RF_1LA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1332_18 : ~halts (TM_from_str "1RB---_1RC0RE_0LD1RF_1RE1LD_1RB0LF_1RA0RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0RD1LF_1LE1RD_1LB0RF_1LA0LG_0RC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1332_19 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_1RB1RE_1LF0LF_1LA0LG_1LF1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1332_20 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE1RD_1RD0LF_0LG1LF_1RC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1332_21 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LD1LE_0LF0RE_1LB0LG_1LF1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1332_22 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RC_0RE0LD_0LC1RF_0RG0RA_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD1LC_0LE0RD_0RC1LF_0LG0LA_0RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1332_23 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1LC_0LB0RD_0LF0RB_0LA0LG_0RG1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=01 *)
Lemma bec7_1332_24 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LA_0LE0RC_1LE1RB_0LB1LG_0LB0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.
