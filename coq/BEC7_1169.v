(* BEC7_1169.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1169) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1169_00 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LC_0RE0RF_1LA1RA_1RG1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1RC_0LE0LF_1RA1LA_1LG1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1169_01 : ~halts (TM_from_str "1RB---_0LB1LC_1RD0LC_0RD0RE_1LF1RE_1LG0LG_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1169_02 : ~halts (TM_from_str "1RB---_0LC0LD_1LE1LD_0LB1LG_1RF1LE_0RA0RF_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1169_03 : ~halts (TM_from_str "1RB---_0LC0RB_0RG1LD_1LE0LF_1RC0LA_1LG0LG_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=4 qL=- d1=0110 *)
Lemma bec7_1169_04 : ~halts (TM_from_str "1RB---_0LC1LF_0LF1LD_0LE1LB_1RF1LG_0RG0RF_0LA0RE") c0.
Proof. solve_becpos7_vm 1000%N 4%nat D G (@nil Sym) (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1169_05 : ~halts (TM_from_str "1RB---_0LC1RG_0LA1RD_1LE1LD_1RB1LF_0LD0LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1169_06 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RF_1LE1RG_1LF0LE_0LA0RB_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LF_1RE1LG_1RF0RE_0RA0LB_1LC0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1169_07 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_0LE1LF_0RA1LC_1LD1RG_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1169_08 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RC_0LD0LE_1LF1RF_0RG0LE_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LC_0RD0RE_1RF1LF_0LG0RE_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1169_09 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RB_1LE1RC_0RG0LF_1LE0LF_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LB_1RE1LC_0LG0RF_1RE0RF_1RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1169_10 : ~halts (TM_from_str "1RB---_1LC0LA_1LF0LD_1RE0LD_0RE0RB_0LG0LA_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1169_11 : ~halts (TM_from_str "1RB---_1LC0RA_0RF1RD_1LE1RD_1LF0LE_0RG0LE_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LF1LD_1RE1LD_1RF0RE_0LG0RE_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1169_12 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0RE0LD_0LC1RF_1LE0RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0LE0RD_0RC1LF_1RE0LG_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_1169_13 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_1LF0RF_0RG1RF_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_1RF0LF_0LG1LF_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1169_14 : ~halts (TM_from_str "1RB---_1LC0RE_0LF0RD_1LD1LA_0RB1RE_0RD0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1169_15 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_0LC1LB_0LF1RG_1RB1RA_1LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LE0RD_0RC1RB_0RF1LG_1LB1LA_1RG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1169_16 : ~halts (TM_from_str "1RB---_1LC0RG_0LG0RD_1LF0RE_1RD0LC_0RB0LG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RG0LD_1RF0LE_1LD0RC_0LB0RG_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1169_17 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_0RE0LD_1LC1RF_0RA0RB_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_0LE0RD_1RC1LF_0LA0LB_0RC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1169_18 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_1RC1RD_0RB0LF_0LE1LC_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0LD_1LC1LD_0LB0RF_0RE1RC_1RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1169_19 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LC1LB_1RB1RF_0LD1RC_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0RC1RB_1LB1LF_0RD1LC_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1169_20 : ~halts (TM_from_str "1RB---_1LC1RA_1LD0LC_1RE0LF_1RG0RF_0RB1LE_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RD0RC_1LE0RF_1LG0LF_0LB1RE_0RB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1169_21 : ~halts (TM_from_str "1RB---_1LC1RA_1LE0LD_0LB0LC_1RF1RF_1RA0RG_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RE0RD_0RB0RC_1LF1LF_1LA0LG_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1169_22 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0LD_1RC0RB_0RA0RF_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1LE0RD_1LC0LB_0LA0LF_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1169_23 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB0LE_1RF1LE_1RG0LG_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB0RE_1LF1RE_1LG0RG_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1169_24 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE1LB_1RA0RF_0LG1RG_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE1RB_1LA0LF_0RG1LG_1LD0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
