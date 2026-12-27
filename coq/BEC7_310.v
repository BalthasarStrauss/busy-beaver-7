(* BEC7_310.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 310) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_310_00 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RE0LD_1LB---_1RA1LE_1RG0RE_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_310_01 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_1RC0LE_1LC0LD_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_310_02 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LD1LB_1LE1LD_1RF1RG_---1RA_0LD0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_310_03 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE1LD_1RC0LB_1RA1LE_0LD0RG_1RB---") c0.
Proof. solve_bec7_vm 1000%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_310_04 : ~halts (TM_from_str "1RB0RB_0RC0RE_1LD0RC_0LD1RE_1LF1LG_1LG1LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0LE_1RD0LC_0RD1LE_1RF1RG_1RG1RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_310_05 : ~halts (TM_from_str "1RB0RB_0RC1RE_0LD1LA_1LA---_1LF0RE_0LG1LF_0RD0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=01 d1=01 *)
Lemma bec7_310_06 : ~halts (TM_from_str "1RB0RB_1LC0RA_0RE0LD_0LC---_1LF1RE_1LB1LG_1RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_0LE0RD_0RC---_1RF1LE_1RB1RG_1LG0RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_310_07 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LD0LF_0LE1LD_1RA0LD_0RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_310_08 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LD---_1LE1RD_0LF0LE_1RG1LF_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LD_1RD---_1RE1LD_0RF0RE_1LG1RF_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_310_09 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LD---_1RF1LE_1LD0LE_1LB0RG_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LA_0RD---_1LF1RE_1RD0RE_1RB0LG_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_310_10 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD1RF_1LE1RD_0RC0LE_1RG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LA_1RD1LF_1RE1LD_0LC0RE_1LG0LA_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_310_11 : ~halts (TM_from_str "1RB0RB_1RC1RB_0RD0RG_1LE0RD_0LE0LF_1RA1LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LB_0LD0LG_1RE0LD_0RE0RF_1LA1RF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_310_12 : ~halts (TM_from_str "1RB0RC_1LC0RB_0LC0LD_1RE1LD_1RA1RF_1RA0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LB_0RC0RD_1LE1RD_1LA1LF_1LA0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_310_13 : ~halts (TM_from_str "1RB0RC_1LC0RF_---1LD_1LE1RD_1LA0LC_0RG0RF_1LG0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_310_14 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LE0LD_0LB0LF_1LA0RE_1RE1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_310_15 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RC_1RG0RE_1LF1RE_0LD0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LC_1LG0LE_1RF1LE_0RD0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_310_16 : ~halts (TM_from_str "1RB0RC_1RC1LF_0LD0RA_0LF1LE_---1LC_1LB1RG_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_310_17 : ~halts (TM_from_str "1RB0RD_0RC---_1RD1LG_1LE1RC_1LF0LE_1RA0LA_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1LD1RG_1RE1LC_1RF0RE_1LA0RA_0LF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_310_18 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0RF_1LE0RE_1RB0LE_1RG0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD0LF_1RE0LE_1LB0RE_1LG0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_310_19 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RD_1LE0RA_0LF0LE_0RA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LD_1RE0LA_0RF0RE_0LA0RG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E F [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_310_20 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD1LC_1RE0LD_0RB1RE_---1RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RD1RC_1LE0RD_0LB1LE_---1LG_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_310_21 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD1LF_0RG1LE_1RB0LE_1LE0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD1RF_0LG1RE_1LB0RE_1RE0LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_310_22 : ~halts (TM_from_str "1RB0RE_0LC0LG_1LD1LB_1LE---_1RF1LE_1RG0RF_0LC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=10 *)
Lemma bec7_310_23 : ~halts (TM_from_str "1RB0RE_1LC---_1RF1LD_0RE0LG_0LC1LB_1RA0RF_1LE1LD") c0.
Proof. solve_bec7_vm 1000%N 2%nat C F F [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_310_24 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LE0LD_1LB---_1RF0LE_0RF0RA_1LA1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
