(* BEC7_1407.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1407) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1407_00 : ~halts (TM_from_str "1RB---_1RC0RB_1RD1RB_0RE1RD_1LF0RD_0LG0LA_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1LD1LB_0LE1LD_1RF0LD_0RG0RA_0RG1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1407_01 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RB_0LF0LE_1LF0LD_1LG0RE_0LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1407_02 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LF_0RE0LD_1LC1RE_1RA0RG_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RF_0LE0RD_1RC1LE_1LA0LG_0RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1407_03 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LG_1RE0LE_0RF0LD_1LG1RB_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RG_1LE0RE_0LF0RD_1RG1LB_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1407_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RC_0LE0LD_1RE0RF_1LD1RB_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LC_0RE0RD_1LE0LF_1RD1LB_1LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1407_05 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_1RB1LE_1LA0LF_1LB0LG_1LE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1407_06 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE0LB_0LF0LG_1RD0LG_1LA0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1407_07 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RC_0LD0LE_1RF1RC_0RG1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RC_1RD0LC_0RD0RE_1LF1LC_0LG1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1407_08 : ~halts (TM_from_str "1RB0LA_0LB0RC_1LD1RE_1LA1RD_1RF0RE_1RD0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB0LC_1RD1LE_1RA1LD_1LF0LE_1LD0LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1407_09 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RD1LB_1RE---_0LC1RD_1LF0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1LD1RB_1LE---_0RC1LD_1RF0LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1407_10 : ~halts (TM_from_str "1RB0LA_0LC1RF_1RD1RC_1LE1LF_1RC1LA_1RC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LF_1LD1LC_1RE1RF_1LC1RA_1LC0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1407_11 : ~halts (TM_from_str "1RB0LA_0LC1RF_1RE0LD_0RE1LC_1LA1RE_0RC0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LF_1LE0RD_0LE1RC_1RA1LE_0LC0LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1407_12 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LD1RE_1LA0LG_---1RF_1LB0RG_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LD_1RD1LE_1RA0RG_---1LF_1RB0LG_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1407_13 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RG_0RD1RF_1LB0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LG_0LD1LF_1RB0RC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1407_14 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RB_1RB1RF_1RB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LB_1LB1LF_1LB0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1407_15 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_---1RF_1RB0RD_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_---1LF_1LB0LD_0RE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1407_16 : ~halts (TM_from_str "1RB0LA_1LC0RB_0RC1RD_1RF0LE_---1LD_1LG0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LB_0LC1LD_1LF0RE_---1RD_1RG0LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1407_17 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LG0LD_1RE---_0RF0RE_1LA1RF_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1407_18 : ~halts (TM_from_str "1RB0LB_1LA0RC_1RC1RD_1LE0RG_1LF0RE_0LF1LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0LC_1LC1LD_1RE0LG_1RF0LE_0RF1RA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1407_19 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LE1LD_0RA0RF_1RA1LF_---1LG_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1407_20 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RE1LD_1LC0LD_1RB1RE_0RA1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_0LE1RD_1RC0RD_1LB1LE_0LA1LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1407_21 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RE0LD_0LC1LF_0RF0RG_0RE---_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1407_22 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD0LF_0RE0LD_1LC1RE_1RG1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD0RF_0LE0RD_1RC1LE_1LG1LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1407_23 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LD0LA_1RE1LC_1LG0RF_1RD0RE_---0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C F E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1407_24 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LD0LA_1RE1LC_1LG0RF_1RD0RE_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
