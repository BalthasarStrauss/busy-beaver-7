(* BEC7_1848.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1848) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1848_00 : ~halts (TM_from_str "1RB---_0LB1LC_0RD0RE_1RF1RE_0RC0LF_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_0LD0LE_1LF1LE_0LC0RF_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1848_01 : ~halts (TM_from_str "1RB---_0LC0LB_0RG0LD_0LE0RD_0RF1LF_1RG1LA_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1848_02 : ~halts (TM_from_str "1RB---_0LC0LG_1RE0LD_0LB1LC_1RF1LE_0RG0RF_1LA1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1848_03 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_0RD0LE_1LF0LG_1RB1LF_0RC1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1848_04 : ~halts (TM_from_str "1RB---_0LC0RB_1RE1LD_0LE1LF_0LF0LE_1RG0RA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1848_05 : ~halts (TM_from_str "1RB---_0LC1RD_1RA1LB_1RE1LD_0LF0RE_0LG0RA_0LD1LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1848_06 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RD_1LB1LE_0RF1RE_1LD0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LD_1RB1RE_0LF1LE_1RD0LG_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1848_07 : ~halts (TM_from_str "1RB---_0RC0LD_0LD0RG_1LE0LA_1RF0LB_1RG1LF_1RC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1848_08 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RF_1LE1RC_1LF0LE_0RG0LE_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LF_1RE1LC_1RF0RE_0LG0RE_0RB1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1848_09 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RC_0LD0LE_1LF1RF_0RG0LE_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1RD0LC_0RD0RE_1RF1LF_0LG0RE_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1848_10 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RG_1LB1RC_1LF0LE_1LF0LG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LG_1RB1LC_1RF0RE_1RF0RG_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E G [0;1] [0;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1848_11 : ~halts (TM_from_str "1RB---_0RC0LF_1LB1RD_1RE0RF_1LF0RG_0LB1LB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RB1LD_1LE0LF_1RF0LG_0RB1RB_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1848_12 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RB_1RE0LE_1RF1RA_1LG1RF_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LB_1LE0RE_1LF1LA_1RG1LF_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1848_13 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1LF_0RE1RB_1LB1RF_1LC0RF_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1848_14 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LG_1LE0LA_0RC0LF_1RC1LF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1848_15 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0RG_1LE1RD_0LF0LE_0RA1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_1LD0LG_1RE1LD_0RF0RE_0LA1RE_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=011 *)
Lemma bec7_1848_16 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RF_1LE1RA_1RD0LF_1LE0LG_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RD0LF_1RE1LA_1LD0RF_1RE0RG_0RE1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A F F (@nil Sym) (@nil Sym) [0;1;1] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1848_17 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RC_0LD1LE_1RF0RG_0LD1RE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LC_0RD1RE_1LF0LG_0RD1LE_1LB0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1848_18 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RA_1RF0LE_0RC1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LA_1LF0RE_0LC1LG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1848_19 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RC_0LD0LE_1RA1RC_1LF0RG_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LC_0RD0RE_1LA1LC_1RF0LG_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1848_20 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RD_1LE1RE_0LF0LE_0RA1RA_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0RD0LD_1RE1LE_0RF0RE_0LA1LA_0RD0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1848_21 : ~halts (TM_from_str "1RB---_0RC1RG_0LD1RC_1LE0RD_0LF0LE_0RA1RG_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0RD1LC_1RE0LD_0RF0RE_0LA1LG_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1848_22 : ~halts (TM_from_str "1RB---_1LC0LA_1RF0LD_0RE0LB_0LB0RG_1RG1LF_1RE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1848_23 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1RC_1LE0LD_0RF1RC_0RA1RF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RD1LC_1RE0RD_0LF1LC_0LA1LF_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1848_24 : ~halts (TM_from_str "1RB---_1LC0RA_0RD1LD_0RE0LD_0LG1RF_0RB1RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LD1RD_0LE0RD_0RG1LF_0LB1LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
