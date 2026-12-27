(* BEC7_737.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 737) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_737_00 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LC_1RE0RF_1RA0LF_1RG1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1RC_1LE0LF_1LA0RF_1LG1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_737_01 : ~halts (TM_from_str "1RB---_0LB1LC_1LD1RC_1LA0LE_0LF1LE_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_737_02 : ~halts (TM_from_str "1RB---_0LC0LD_1RA1LB_1LG0RE_1RF0LG_1LB0RF_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_737_03 : ~halts (TM_from_str "1RB---_0LC0RA_1RF1RD_1LE0RD_0LE1LF_1LC0RG_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LA_1LF1LD_1RE0LD_0RE1RF_1RC0LG_0RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_737_04 : ~halts (TM_from_str "1RB---_0LC0RB_0RG1LD_1LE0LF_1RC0LG_1LG0LA_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_737_05 : ~halts (TM_from_str "1RB---_0LC1LB_1RD1LC_0RE0RD_1LF1RE_1LG0LB_0LD0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_737_06 : ~halts (TM_from_str "1RB---_0LC1LF_1RD0RC_0LE0LG_1LA1LD_1RC1LF_0LE0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_737_07 : ~halts (TM_from_str "1RB---_0LC1RA_0LC1RD_0LE0RF_1RA1LD_1LF1RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_0RC1LD_0RE0LF_1LA1RD_1RF1LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_737_08 : ~halts (TM_from_str "1RB---_0LC1RB_1RD0RC_1LE0LF_0LG1LF_0LD0RA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C B [0;1] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_737_09 : ~halts (TM_from_str "1RB---_0LC1RD_0RC0RD_1LE1LG_0LF1LF_1LA1LF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_737_10 : ~halts (TM_from_str "1RB---_0RC0LC_1RD1LE_1LE0RD_0LB1LF_1LE0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_737_11 : ~halts (TM_from_str "1RB---_0RC0RA_0LC1LD_1RE0LG_1LF1RD_1LC0RF_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_0RC1RD_1LE0RG_1RF1LD_1RC0LF_1LA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_737_12 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RC_0LD0LE_1LF0RG_1RE0LE_1RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1RD0LC_0RD0RE_1RF0LG_1LE0RE_1LG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_737_13 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RC_0LD0LE_1RF1LE_1RA0RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RD0LC_0RD0RE_1LF1RE_1LA0LG_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_737_14 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RB_0LB0LE_1LF1LA_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_737_15 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0RF_1LE1RC_1LF0LE_0RG0LE_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1LD0LF_1RE1LC_1RF0RE_0LG0RE_0RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_737_16 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RB_0LE0LF_0LD1RF_1RB1LC_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD0LB_0RE0RF_0RD1LF_1LB1RC_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_737_17 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RG_1LE0LB_1RA0LF_0LE0LB_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LG_1RE0RB_1LA0RF_0RE0RB_0LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_737_18 : ~halts (TM_from_str "1RB---_1LC0LC_0RD1RC_1LE0RG_1LF1RB_1RD0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0LD1LC_1RE0LG_1RF1LB_1LD0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_737_19 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0RE0LD_0LC1RF_0RG1RF_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0LE0RD_0RC1LF_0LG1LF_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_737_20 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_1RE0LD_1RF1RC_0RG1RA_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_1LE0RD_1LF1LC_0LG1LA_1LG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_737_21 : ~halts (TM_from_str "1RB---_1LC0RE_1LG1LD_1LA1LB_0RB1RF_1RB0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_737_22 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1RC_0RE0LD_1LF0RG_0LB1RA_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD1LC_0LE0RD_1RF0LG_0RB1LA_1LB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_737_23 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_1RC0RD_0RB0LF_0LE1LC_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0LD_1LC0LD_0LB0RF_0RE1RC_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_737_24 : ~halts (TM_from_str "1RB---_1LC1LB_0LF0LD_1LE1RD_1LA0LB_1RG0LC_0RG0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
