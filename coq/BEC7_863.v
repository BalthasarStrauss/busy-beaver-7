(* BEC7_863.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 863) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_863_00 : ~halts (TM_from_str "1RB---_1LC1RE_0RD0LC_1LB1LE_1RB0RF_0RC0RG_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0LD0RC_1RB1RE_1LB0LF_0LC0LG_1RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_863_01 : ~halts (TM_from_str "1RB---_1RC0LC_1RD0RA_1LE1RB_1LF0LE_0LG0LB_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_1LD0LA_1RE1LB_1RF0RE_0RG0RB_1LE0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_863_02 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RG_1LF0LE_0LC1LE_1LB0RE_0RC0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_863_03 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_0RE0LD_0LC1RF_1LE0RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_0LE0RD_0RC1LF_1RE0LG_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_863_04 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RG_1LE1RD_1LF0LE_0RC0LE_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LG_1RE1LD_1RF0RE_0LC0RE_0LB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_863_05 : ~halts (TM_from_str "1RB---_1RC0RB_0LD1RA_1LF1LE_0LF0RD_1LG0LD_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_863_06 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_0LG0RE_1LC0LE_1RA1RD_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=10 d1=1 *)
Lemma bec7_863_07 : ~halts (TM_from_str "1RB---_1RC0RD_0LD0LE_0LF1LC_1LF0LA_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G B [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_863_08 : ~halts (TM_from_str "1RB---_1RC0RD_0LD1RB_0RB0RE_1LF1RA_0LG1LC_1RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0RD1LB_0LB0LE_1RF1LA_0RG1RC_1LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_863_09 : ~halts (TM_from_str "1RB---_1RC0RG_0LD1LD_1RA1RE_1LF0RE_0LF0LD_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RD1RD_1LA1LE_1RF0LE_0RF0RD_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_863_10 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RB_0RE0LD_0RF1RE_0LG0RG_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LB_0LE0RD_0LF1LE_0RG0LG_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_863_11 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RB_1LE0LE_0RC0LF_1RE0LE_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LB_1RE0RE_0LC0RF_1LE0RE_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_863_12 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA1LE_1LA1LF_1RG1RG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_863_13 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LG0RF_1LG1LB_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_863_14 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE1RD_1LC0LF_0LG1LF_1LB1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_863_15 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1LE0LF_1LG1LF_0LD0RB_1LB1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_863_16 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1LE0RG_1LA1LF_0LD0LE_1LF0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_863_17 : ~halts (TM_from_str "1RB---_1RC1RE_0LD1LF_1RF1LE_1RB0LE_1RB0RG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LE_0RD1RF_1LF1RE_1LB0RE_1LB0LG_0LA1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_863_18 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RB_1LE1LD_1RB0LG_0LA0RF_0LD1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_863_19 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0LF0LE_0LD1LC_0RA0LG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0RF0RE_0RD1RC_0LA0RG_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_863_20 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1RC_1LE0RC_1RB0LF_0LE1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1LD1LC_1RE0LC_1LB0RF_0RE1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_863_21 : ~halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1RE0RG_1RF0RC_1LA1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LC_1LD1RA_1LE0LG_1LF0LC_1RA1LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_863_22 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RG1LA_1RE0RD_1RF1RC_1RB1RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_1LG1RA_1LE0LD_1LF1LC_1LB1LE_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_863_23 : ~halts (TM_from_str "1RB0LA_0LC1RD_1LF1LD_1LE0RG_1RF---_1LA0LG_0RD0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_863_24 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0LG_1RE1LC_1RF0RE_1LA1RE_1LD1LB") c0.
Proof. solve_bec7_vm 1000%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
