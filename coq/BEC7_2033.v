(* BEC7_2033.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2033) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2033_00 : ~halts (TM_from_str "1RB---_0LC0RE_1LF0LD_1LA1LC_1RF1LB_1RG1LF_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2033_01 : ~halts (TM_from_str "1RB---_0LC1RD_1LA1LC_1LF1LE_1RF0LE_0RF0RG_1LB1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2033_02 : ~halts (TM_from_str "1RB---_0LC1RG_0RD1RC_1LE0RC_0LE1LF_1RC0LG_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_0LD1LC_1RE0LC_0RE1RF_1LC0RG_1LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2033_03 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RF_1LB0RG_0LB0RG_1LA1RB_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LF_1RB0LG_0RB0LG_1RA1LB_1LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2033_04 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RC_0LD0LE_1RF1LF_1RG0LE_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LC_0RD0RE_1LF1RF_1LG0RE_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2033_05 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0RF_0LB1RC_1LF0LE_0RG0LE_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1LD0LF_0RB1LC_1RF0RE_0LG0RE_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2033_06 : ~halts (TM_from_str "1RB---_1LC0LB_1RE1LD_1LC1LF_1RA1RE_1LB1RG_1RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LE1RD_1RC1RF_1LA1LE_1RB1LG_1LF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2033_07 : ~halts (TM_from_str "1RB---_1LC0LD_1LE1LA_0LB1LB_1RF1LE_1RG0RF_1LC0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2033_08 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LA_0LG1LB_1RF1LE_1RG0RF_1LC0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2033_09 : ~halts (TM_from_str "1RB---_1LC0RA_0LD1RD_0RG1RE_1LF1RE_0RC0LF_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0RD1LD_0LG1LE_1RF1LE_0LC0RF_0RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2033_10 : ~halts (TM_from_str "1RB---_1LC0RA_0LE0LD_0LC0LE_1RE0RF_0LG1RF_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0RE0RD_0RC0RE_1LE0LF_0RG1LF_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2033_11 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0RE0LD_0LF0RA_1LG1RD_0RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0LE0RD_0RF0LA_1RG1LD_0LF0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2033_12 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RA1LE_1RF0LE_0RG1RG_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LA1RE_1LF0RE_0LG1LG_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2033_13 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_1RE0LD_1RF0RC_0RG1RA_1RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_1LE0RD_1LF0LC_0LG1LA_1LG0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2033_14 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RA1LE_1RD1LF_1RC0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2033_15 : ~halts (TM_from_str "1RB---_1LC0RD_0RD1LB_1LE1RD_0RA1RF_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0LD1RB_1RE1LD_0LA1LF_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2033_16 : ~halts (TM_from_str "1RB---_1LC0RD_0RD1RC_1LE0RG_1LF---_1RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0LD1LC_1RE0LG_1RF---_1LC0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2033_17 : ~halts (TM_from_str "1RB---_1LC0RE_1RE1LD_0LC0RG_0RB0LF_1RA1LG_0LD0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2033_18 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_0RE0RF_1RD1RA_1LG1RF_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RD0RC_0LE0LF_1LD1LA_1RG1LF_1LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2033_19 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_1RC1RD_0RG0LF_0LC0LE_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE1LD_1LC1LD_0LG0RF_0RC0RE_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2033_20 : ~halts (TM_from_str "1RB---_1LC1LC_1RE0LD_1LC0LD_0LG0RF_0RE1RA_1RC1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2033_21 : ~halts (TM_from_str "1RB---_1LC1LD_1LA0LB_0RC1LE_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2033_22 : ~halts (TM_from_str "1RB---_1LC1LD_1RE0LD_0RA0LB_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2033_23 : ~halts (TM_from_str "1RB---_1LC1RA_0RA1LD_1RE0RF_0RC1RC_1LG0RF_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LA1RD_1LE0LF_0LC1LC_1RG0LF_0RG1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2033_24 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_0LB1RE_1LF0RG_1RG1LC_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_0RB1LE_1RF0LG_1LG1RC_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
