(* BEC7_1280.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1280) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1280_00 : ~halts (TM_from_str "1RB0LA_0LB1LC_1RD0LB_1LG1RE_0RF---_1RC0RF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1RC_1LD0RB_1RG1LE_0LF---_1LC0LF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1280_01 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RG_1LE1RE_0RB0LD_1LA1RF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LG_1RE1LE_0LB0RD_1RA1LF_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1280_02 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RE_1LA1RF_1RD1LE_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LE_1RA1LF_1LD1RE_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1280_03 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA0LE_1RF1RE_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA0RE_1LF1LE_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1280_04 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RB_1LD1RF_1LB0RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LB_1RD1LF_1RB0LG_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1280_05 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RF_0LD1RF_1RB0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LF_0RD1LF_1LB0LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1280_06 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RF_1LE0RA_1RC0LE_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LF_1RE0LA_1LC0RE_---1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1280_07 : ~halts (TM_from_str "1RB0LA_0RC1RC_1LD1RG_1RE0LD_0RF1RE_1LC0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LC_1RD1LG_1LE0RD_0LF1LE_1RC0LA_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1280_08 : ~halts (TM_from_str "1RB0LA_1LC---_0RE0LD_0RB0RF_1RF1RE_1LG0RC_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_0LE0RD_0LB0LF_1LF1LE_1RG0LC_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1280_09 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1LF0RC_0RG1LF_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1RF0LC_0LG1RF_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1280_10 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RG1LA_0RB1RE_1RF0RC_1RB1RF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1LG1RA_0LB1LE_1LF0LC_1LB1LF_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1280_11 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0RD_0RE1RD_1LF1RE_0LG0LF_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1LD0LD_0LE1LD_1RF1LE_0RG0RF_0LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1280_12 : ~halts (TM_from_str "1RB0LB_1LC0LG_1LE0LD_1RE1LA_1RF1LE_0LD0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1280_13 : ~halts (TM_from_str "1RB0LB_1LC1RE_0RD1RC_1LE0RA_1LF0RG_0LB0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_0LD1LC_1RE0LA_1RF0LG_0RB0RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1280_14 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD1RC_0RB0LD_1LF0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD1LC_0LB0RD_1RF0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1280_15 : ~halts (TM_from_str "1RB0LB_1RC1RF_1RD0RC_0RE1RC_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LF_1LD0LC_0LE1LC_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_1280_16 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA---_1LB1LE_1RF1LE_0RG0RF_0LD0LC") c0.
Proof. solve_bec7_vm 1000%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1280_17 : ~halts (TM_from_str "1RB0LC_0LC---_1RF0RD_1RE0LE_1RC0RA_1LG1RF_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC---_1LF0LD_1LE0RE_1LC0LA_1RG1LF_1RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1280_18 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD1LF_1LE1RG_0LA1LD_1RB1LF_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1280_19 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LD1LC_1LE0LF_1RF0LE_0RF0RG_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1280_20 : ~halts (TM_from_str "1RB0LC_1LC1LA_0LD1LC_1LE---_1RF1LE_0RG0RF_1LB1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1280_21 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0LA_1RE1LA_1RF1LE_1RG0RF_0LC0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1280_22 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LD1LC_1RB1LG_0LF0RE_0RA---_0RA0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C E B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1280_23 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF1RD_1LA1LD_0RB1RE_1LA1LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1280_24 : ~halts (TM_from_str "1RB0LD_1LC1RA_0RD0LC_0LB1RE_1RF0RG_1LF0RB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LA_0LD0RC_0RB1LE_1LF0LG_1RF0LB_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
