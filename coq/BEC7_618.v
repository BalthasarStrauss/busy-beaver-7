(* BEC7_618.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 618) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_618_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_1LE0LF_0RF1LC_1LG1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_1RE0RF_0LF1RC_1RG1LF_---0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_618_01 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_1RA1LE_0RF0LC_0RA0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_1LA1RE_0LF0RC_0LA0LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_618_02 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RF0LD_1LE0LG_0LB---_1RA1LG_1LF0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_618_03 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RF1LD_0LE---_1LB0RG_1RA1LF_0LD0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_618_04 : ~halts (TM_from_str "1RB0RA_1RC0LC_1LD1LF_---0LE_0RA0LB_1RA1LG_1LF1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_618_05 : ~halts (TM_from_str "1RB0RA_1RC0RB_1LD0RA_1LF1LE_0LE0LC_0RG0LG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LB_1RD0LA_1RF1RE_0RE0RC_0LG0RG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [0] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_618_06 : ~halts (TM_from_str "1RB0RB_0RC0RA_1RD0RG_1LE1RD_0LF0LE_0RA1LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0LA_1LD0LG_1RE1LD_0RF0RE_0LA1RD_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_618_07 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LC1LD_1RD1RE_0RF0LA_1LA1RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LB_0RC1RD_1LD1LE_0LF0RA_1RA1LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_618_08 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD0LC_0RE0RG_1RF---_0RD1LC_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD0RC_0LE0LG_1LF---_0LD1RC_1RB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_618_09 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RE1LG_1LB0RF_1RE0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1LE1RG_1RB0LF_1LE0LA_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_618_10 : ~halts (TM_from_str "1RB0RB_1RC---_1RD1RA_0RE1RD_1LF0RD_0LG0LA_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1LD1LA_0LE1LD_1RF0LD_0RG0RA_0RG1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_618_11 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LD0LF_0LE1LD_1RA0RF_0LC0LG_---0RB") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_618_12 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RG_0RF1LE_0LE0LC_---1RB_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD1LG_0LF1RE_0RE0RC_---1LB_0LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_618_13 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RD1RC_1LE0RD_0LE0LF_1RA1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LG_1LD1LC_1RE0LD_0RE0RF_1LA1RF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_618_14 : ~halts (TM_from_str "1RB0RC_0RC1RE_1LD0LF_1RE1LD_1LA0RE_1LG1LC_---0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_618_15 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF0RC_---1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF0LC_---1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_618_16 : ~halts (TM_from_str "1RB0RC_1LC---_0RA1RD_1RG0LE_1LD1LF_1LD1LG_1LE0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_618_17 : ~halts (TM_from_str "1RB0RC_1LC0LE_1LD1LD_1LA0LG_1RF1LE_0RB0RF_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_618_18 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RE0LD_0LC1RF_1RA0RF_1LG1RF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LE0RD_0RC1LF_1LA0LF_1RG1LF_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_618_19 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RD0LC_1LE1RF_0LB---_0RG1LB_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LD0RC_1RE1LF_0RB---_0LG1RB_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=001 *)
Lemma bec7_618_20 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_0LG0LE_0RC1LF_1LE1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RB1LA_0RG0RE_0LC1RF_1RE1RD_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A E (@nil Sym) (@nil Sym) [0;1;1] [0;0;1] [1;1;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_618_21 : ~halts (TM_from_str "1RB0RC_1RC1LF_1LD0RA_0RD0LE_0LF1LC_1LB0RG_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_618_22 : ~halts (TM_from_str "1RB0RD_0RC0RF_1LD---_1LE1RD_1LA0LE_1RG1RC_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LF_1RD---_1RE1LD_1RA0RE_1LG1LC_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=01 d1=01 *)
Lemma bec7_618_23 : ~halts (TM_from_str "1RB0RD_1LC0LC_1RA0LB_1RE1RF_1RC1LF_---0RG_1LE0RD") c0.
Proof. solve_bec7_vm 1000%N 4%nat B D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_618_24 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RF0RA_1LA---_1LG1RF_1RE0RC_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RE_1LF0LA_1RA---_1RG1LF_1LE0LC_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
