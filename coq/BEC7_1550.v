(* BEC7_1550.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1550) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1550_00 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RB_0RC1LE_0LG0LF_1LD0LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD1LB_0LC1RE_0RG0RF_1RD0RF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1550_01 : ~halts (TM_from_str "1RB0RC_0LC0RB_1LF1LD_1LE0RA_1LA0LE_1RD1LG_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1550_02 : ~halts (TM_from_str "1RB0RC_0RC0LF_1LD0RA_1LE0LD_0LA0RD_1LG0LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1550_03 : ~halts (TM_from_str "1RB0RC_1LA---_1LD0LC_0RE1LC_1RG1RF_1RE1RA_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_1RD0RC_0LE1RC_1LG1LF_1LE1LA_0RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1550_04 : ~halts (TM_from_str "1RB0RC_1LC---_0RA1RD_1RA0LE_1LD1LF_1LD1LG_1LE1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1550_05 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE0LD_1LC0LC_1LG0RF_1LA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE0RD_1RC0RC_1RG0LF_1RA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1550_06 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RD1RC_1LE0RD_0LE0LF_1RB1LG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1LD1LC_1RE0LD_0RE0RF_1LB1RG_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1550_07 : ~halts (TM_from_str "1RB0RC_1RC1LF_1LD0RA_0LE1RA_0LF1LD_1LB0RG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1550_08 : ~halts (TM_from_str "1RB0RC_1RC1LF_1LD0RA_1RB0LE_---1LC_1LB1RG_0LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1550_09 : ~halts (TM_from_str "1RB0RC_1RC1LG_0LD0RA_0LG0RE_0LF1LC_1LE---_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1550_10 : ~halts (TM_from_str "1RB0RC_1RC1RA_1LD1RC_0RE0LD_1LF1RE_1LA1LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LA_1RD1LC_0LE0RD_1RF1LE_1RA1RG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1550_11 : ~halts (TM_from_str "1RB0RC_1RC1RE_1RD0LF_1RE1LD_1LA0RE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1550_12 : ~halts (TM_from_str "1RB0RD_0RC1LG_1LD---_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1RG_1RD---_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1550_13 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RA_1LE1LF_1RB0LE_1RF0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LA_1RE1RF_1LB0RE_1LF0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1550_14 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_0LE1LD_1RF1LF_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1550_15 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE1LF_0RD0RG_1LG---_1RB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1550_16 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD0RG_0RA1RE_1LF1RE_0LD0LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RD_1RD0LG_0LA1LE_1RF1LE_0RD0RF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1550_17 : ~halts (TM_from_str "1RB0RE_0RC1RA_1RD1RD_1LB0LD_1LF0RG_1LD1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LA_1LD1LD_1RB0RD_1RF0LG_1RD1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1550_18 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1RF_1LE1RG_1RB0LE_0LA0RD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1LF_1RE1LG_1LB0RE_0RA0LD_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1550_19 : ~halts (TM_from_str "1RB0RE_0RC1RF_0LD0LC_1LA1LD_1LC1RE_0RA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LF_0RD0RC_1RA1RD_1RC1LE_0LA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1550_20 : ~halts (TM_from_str "1RB0RE_1LC---_0RD1RC_1LE1RD_1LF1RG_0RD0LF_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0LD1LC_1RE1LD_1RF1LG_0LD0RF_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1550_21 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LC0LD_0RE0LA_1RF---_0RG1RE_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LB_0RC0RD_0LE0RA_1LF---_0LG1LE_1RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1550_22 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LD0LC_0RE0LB_1RF0RE_0RA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0RD0RC_0LE0RB_1LF0LE_0LA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1550_23 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_0LF0LB_0RG0RB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_0RF0RB_0LG0LB_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1550_24 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_1RD0LB_0RE0RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_1LD0RB_0LE0LG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
