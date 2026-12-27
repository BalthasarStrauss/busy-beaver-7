(* BEC7_1678.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1678) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1678_00 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LD1LC_1RA0LE_1LF0LF_1RA0RG_1RB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0101 *)
Lemma bec7_1678_01 : ~halts (TM_from_str "1RB1RC_1RC1RA_1LD0RA_1LF0LE_1LG1LD_1LB1RE_---1LC") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C A (@nil Sym) (@nil Sym) [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1678_02 : ~halts (TM_from_str "1RB1RD_0LB0LC_1RA1LC_0RE0RG_1RF---_1LB0RF_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB0RC_1LA1RC_0LE0LG_1LF---_1RB0LF_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1678_03 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1LC_1RE0RE_0RF1RE_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1RC_1LE0LE_0LF1LE_0LG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1678_04 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1LC_1RE1RG_1LF---_0RG1RF_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1RC_1LE1LG_1RF---_0LG1LF_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1678_05 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LD1RC_0RE0LD_0LB0RF_---1RG_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_1RD1LC_0LE0RD_0RB0LF_---1LG_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1678_06 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LC_0RA0RE_---1LF_1LG0RC_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RC_0LA0LE_---1RF_1RG0LC_1RC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1678_07 : ~halts (TM_from_str "1RB1RD_1RC0RB_0LD1LE_0LF1LC_1RB1LE_0RG1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1678_08 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_1LA0LF_1LE1LD_---0LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1678_09 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LA0RD_1RE1RD_0RF---_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RB_1RA0LD_1LE1LD_0LF---_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1678_10 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0LA_0RE0RA_1LF0RD_0LF1RG_1LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD0RA_0LE0LA_1RF0LD_0RF1LG_1RC1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1678_11 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_1LA1RG_1LF0RE_0LF0LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_1RA1LG_1RF0LE_0RF0RA_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1678_12 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_1LB1RD_0RF0RG_0LC1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_1RB1LD_0LF0LG_0RC1LF_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1678_13 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA0RC_1RC1LD_0LG1LF_1RD0LE_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1678_14 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LD1LC_1RA0LF_1LD0RE_0LA1LB_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1678_15 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RG_0LE0RF_1RD---_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LG_0RE0LF_1LD---_1LE0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1678_16 : ~halts (TM_from_str "1RB1RE_1RC1LF_1RD1LC_1LE0RD_0LB0LA_0RG0LF_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1678_17 : ~halts (TM_from_str "1RB1RE_1RC1RF_1RD1LA_0LD1LA_1LD0RE_0RG---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_1LD1RA_0RD1RA_1RD0LE_0LG---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1678_18 : ~halts (TM_from_str "1RB1RF_0LC0RG_1RA0RD_1LE1RD_1LC0LE_0RB0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LG_1LA0LD_1RE1LD_1RC0RE_0LB0RE_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1678_19 : ~halts (TM_from_str "1RB1RF_0LC1LD_1LD1LB_0LE1LG_1RF0LE_0RF0RA_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1678_20 : ~halts (TM_from_str "1RB1RF_0LC1RE_0RG1LD_1RB0LD_1LE0RA_1RA1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LE_0LG1RD_1LB0RD_1RE0LA_1LA1LC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1678_21 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1RG_---0RF_1RD0RA_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LG_---0LF_1LD0LA_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1678_22 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RC_0LD0LE_1RA1RC_---1LG_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0LC_0RD0RE_1LA1LC_---1RG_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1678_23 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA1RC_1RE0LD_0LC---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA1LC_1LE0RD_0RC---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1678_24 : ~halts (TM_from_str "1RB1RF_0RC0RF_0LC0LD_1RA1RE_1LC0RE_1LD0RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LF_0RC0RD_1LA1LE_1RC0LE_1RD0LG_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C [0] [0] [1] [0] 5000%N. Qed.
