(* BEC7_224.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 224) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_224_00 : ~halts (TM_from_str "1RB0RA_1RC0LE_0LD0RG_0LB1RD_1LF1LE_1RG0LD_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_224_01 : ~halts (TM_from_str "1RB0RA_1RC1LF_0LD0RA_1LE1LD_1RF---_1LB0LG_0LE0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_224_02 : ~halts (TM_from_str "1RB0RB_0LC0LF_0LD1LB_0LE1LB_1RF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_224_03 : ~halts (TM_from_str "1RB0RB_0LC0RA_1RE1LD_1LE1LC_0RF1RG_1RA0LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_224_04 : ~halts (TM_from_str "1RB0RB_1LC0RA_0RE0LD_0LC---_1LF0RG_1LB1RC_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_0LE0RD_0RC---_1RF0LG_1RB1LC_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=10 d1=11 *)
Lemma bec7_224_05 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LD0LF_0LE1LD_1RF0LD_1RB0LG_---0RB") c0.
Proof. solve_bec7_vm 1000%N 0%nat D B B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_224_06 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD0LG_0RF1LE_0LE0LC_---0LG_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD0RG_0LF1RE_0RE0RC_---0RG_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E D [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_224_07 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LD0RF_0LD0LE_1RA1LE_0RC1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LB_1RD0LF_0RD0RE_1LA1RE_0LC1LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_224_08 : ~halts (TM_from_str "1RB0RC_0RC1RE_1RD0RE_1RE1RD_1LF1RA_---1LG_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1LE_1LD0LE_1LE1LD_1RF1LA_---1RG_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_224_09 : ~halts (TM_from_str "1RB0RC_1LA---_1RF0RD_1RE1RC_0RF0LE_1LG1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_1LF0LD_1LE1LC_0LF0RE_1RG1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_224_10 : ~halts (TM_from_str "1RB0RC_1LC1RB_1LD0LC_0RE1LG_0RF1RD_1LA---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_1RD0RC_0LE1RG_0LF1LD_1RA---_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_224_11 : ~halts (TM_from_str "1RB0RC_1RC0RC_1LD0RA_0LE1LA_1LF1LG_0LA1LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_224_12 : ~halts (TM_from_str "1RB0RC_1RC1RB_1LD1RG_0RB1LE_0RF0LE_0LC---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LB_1RD1LG_0LB1RE_0LF0RE_0RC---_0RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_224_13 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RA1LC_1RE1RD_1LF0RE_0LF0LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LG_1LA1RC_1LE1LD_1RF0LE_0RF0RC_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_224_14 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LC1RA_1LC0LE_1LF---_0LG1LE_0RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_224_15 : ~halts (TM_from_str "1RB0RD_0RC0RF_1RD---_1LE1RD_1LA0LE_1RG0LA_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LF_1LD---_1RE1LD_1RA0RE_1LG0RA_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_224_16 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0RD_1LE1RG_0LF0LE_0RG1LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD0LD_1RE1LG_0RF0RE_0LG1RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_224_17 : ~halts (TM_from_str "1RB0RD_1LC0LB_0RA1LD_1LE0LG_1RF0RE_1LB1RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_0LA1RD_1RE0RG_1LF0LE_1RB1LE_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=01 d1=01 *)
Lemma bec7_224_18 : ~halts (TM_from_str "1RB0RD_1LC0LC_1RA0LB_1RE0LF_1RC1LF_0LG0RA_---1RB") c0.
Proof. solve_bec7_vm 1000%N 4%nat B D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_224_19 : ~halts (TM_from_str "1RB0RD_1LC1RF_---0RD_1LE1RD_1LA0LE_0RG1LG_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_---0LD_1RE1LD_1RA0RE_0LG1RG_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_224_20 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LA1RC_1LE1RD_1LA0LE_0RC1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_0RA1LC_1RE1LD_1RA0RE_0LC1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_224_21 : ~halts (TM_from_str "1RB0RD_1RC---_0LA0RC_1LE0LB_1LF0RF_1LG0LD_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_224_22 : ~halts (TM_from_str "1RB0RE_0RC0RC_1RD1RG_0LA1RD_1LF1RE_1LA0LF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LC_1LD1LG_0RA1LD_1RF1LE_1RA0RF_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_224_23 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD0RC_0LD1LA_1RF0LC_0LD1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD0LC_0RD1RA_1LF0RC_0RD1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_224_24 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RG_1RC---_1LF1RE_0LA0LF_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA1LG_1LC---_1RF1LE_0RA0RF_0RG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
