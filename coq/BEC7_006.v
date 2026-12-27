(* BEC7_006.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 6) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_006_00 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RF_1LB0RG_0LB0RG_0LA0RF_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LF_1RB0LG_0RB0LG_0RA0LF_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_006_01 : ~halts (TM_from_str "1RB---_1LB1LC_1LD1LG_1RE0LC_1RG0RF_0RE1RD_0RB0LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat C F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_006_02 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_0LE0LD_1RE0RF_1LD0RG_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_0RE0RD_1LE0LF_1RD0LG_1LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=01 d1=01 *)
Lemma bec7_006_03 : ~halts (TM_from_str "1RB---_1RC0LA_1LD1LG_1RD0LE_0LD1LF_0RG0RB_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RA_1RD1RG_1LD0RE_0RD1RF_0LG0LB_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_006_04 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LD1LE_0LF1RC_1LA0LG_1LF1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_006_05 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0LD_1LA1LD_1RF0LE_0RF0RG_1LC1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_006_06 : ~halts (TM_from_str "1RB0LA_0LC0RE_0LF1LD_1LA1RG_0RG0RC_0RD---_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_0RF1RD_1RA1LG_0LG0LC_0LD---_1LD0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_006_07 : ~halts (TM_from_str "1RB0LA_0LC1RD_---1LD_0LE0RG_1LF0RD_1LA0LB_0RD1LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F D G [1] [0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_006_08 : ~halts (TM_from_str "1RB0LA_0LC1RG_1LD1RD_0RE0LC_1LC0RF_1LA1RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LG_1RD1LD_0LE0RC_1RC0LF_1RA1LF_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_006_09 : ~halts (TM_from_str "1RB0LA_0RC0RE_0LD0RD_1LA1RB_1LF1RG_1RD1LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LE_0RD0LD_1RA1LB_1RF1LG_1LD1RA_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_006_10 : ~halts (TM_from_str "1RB0LA_0RC1LG_1LD1RE_1LA1RD_1RF0RE_1LB0LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RG_1RD1LE_1RA1LD_1LF0LE_1RB0RD_1LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_006_11 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_---1RF_0LB0RD_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_---1LF_0RB0LD_1RB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_006_12 : ~halts (TM_from_str "1RB0LA_1LC0LB_1LD0LB_1LE---_1RF1LE_1RG0RF_0LA0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_006_13 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_0LF0RC_1RB1RG_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_0RF0LC_1LB1LG_1LF0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_006_14 : ~halts (TM_from_str "1RB0LA_1LC1LG_1LD0LB_1RE1LD_1RF0RE_0LA0RD_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_006_15 : ~halts (TM_from_str "1RB0LB_1LC1LD_---1LA_0LE1LD_1RF0LE_0RF0RG_0LA1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_006_16 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD1LC_1RE0RD_0LF0RE_1LA1LD_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_006_17 : ~halts (TM_from_str "1RB0LB_1RC1LF_0LD1LC_1RE1LE_1RG1LA_---0LE_0LA0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat C G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_006_18 : ~halts (TM_from_str "1RB0LC_1LC---_1LE0LD_0LB1LC_1RF1LE_0LG0RF_1RE1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_006_19 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD1LA_1RF1LE_---0LA_1RG1LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_006_20 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LC1RD_1LF0RE_1LA1RG_1RC1LF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_0RC1LD_1RF0LE_1RA1LG_1LC1RF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_006_21 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF0RD_1LA1LD_0RB1RE_---1LG_1RD0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_006_22 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1RC1RF_0LG---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1LC1LF_0RG---_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_006_23 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RE1LD_0LC1LA_1RF0LG_1LD0RF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_006_24 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_1LA0RE_1RB0LA_---1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LF_1RA0LE_1LB0RA_---1LG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A E [1] [0] [1;1] [1;1] 5000%N. Qed.
