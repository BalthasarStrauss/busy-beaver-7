(* BEC7_1775.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1775) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1775_00 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1LE_0LG1LB_1RF0LE_0RF0RC_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1775_01 : ~halts (TM_from_str "1RB---_1RC1RD_0RD0LG_1RE1RA_1LF0RB_1RB0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_0LD0RG_1LE1LA_1RF0LB_1LB0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B G G (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1775_02 : ~halts (TM_from_str "1RB---_1RC1RD_1RD1RB_0LE0RD_0RG1LF_1LE0LF_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1LD1LB_0RE0LD_0LG1RF_1RE0RF_1LA1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=10 d1=1 *)
Lemma bec7_1775_03 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LE_0LF1LC_1RD0LA_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G B [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1775_04 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RA_0RF1LE_1LD0LE_1RG1RF_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_0RD0LA_0LF1RE_1RD0RE_1LG1LF_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1775_05 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0RE_1LE0RC_0RA0LF_0LE1RD_0RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1LD0LE_1RE0LC_0LA0RF_0RE1LD_0LF1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=0001 *)
Lemma bec7_1775_06 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1LE_1LE1RA_0LC0LF_1RG0LE_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1LD1RE_1RE1LA_0RC0RF_1LG0RE_0LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=10 *)
Lemma bec7_1775_07 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RG1LA_1RE0RD_1RF0RC_1RB1RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_1LG1RA_1LE0LD_1LF0LC_1LB1LE_1RC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1775_08 : ~halts (TM_from_str "1RB0LA_0LC1LE_0RE0RD_1RE---_1LF1RC_1RG0LG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1RE_0LE0LD_1LE---_1RF1LC_1LG0RG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1775_09 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0RG_1LE1RD_0LF0LE_0RA1RB_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD0LG_1RE1LD_0RF0RE_0LA1LB_1LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1775_10 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD1RB_0LE---_1RF1LA_1RD1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD1LB_0RE---_1LF1RA_1LD1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1775_11 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RB_0LE---_---1LA_1RG1LC_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LB_0RE---_---1RA_1LG1RC_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_1775_12 : ~halts (TM_from_str "1RB0LA_0RC1LF_1LD0LE_0LE---_0RA1LA_1RD1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RF_1RD0RE_0RE---_0LA1RA_1LD1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1775_13 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RF_1RE0RA_1LE1LA_---1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LF_1LE0LA_1RE1RA_---1LG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1775_14 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_0LF0RG_0RD0RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_0RF0LG_0LD0LE_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1775_15 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA1RE_1RF0RG_0RD1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_0RD1LE_1RA1LE_1LF0LG_0LD1RF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=10 *)
Lemma bec7_1775_16 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RB_1LE1RF_0RG1RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LB_1RE1LF_0LG1LB_1RC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1775_17 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA1LB_1RB0RF_1RG---_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA1RB_1LB0LF_1LG---_1RC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1775_18 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1LE_1LA1RB_1LB---_1RB0RG_0RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD1RE_1RA1LB_1RB---_1LB0LG_0LE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1775_19 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1LF0RC_0RG1RF_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1RF0LC_0LG1LF_0RA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1775_20 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RE1LA_0RG1LC_---1RF_1RG0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LE1RA_0LG1RC_---1LF_1LG0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_1775_21 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RF1LA_1RC0RE_1LA1RF_1RE0LG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LF1RA_1LC0LE_1RA1LF_1LE0RG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1775_22 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RE1LD_0LC1RB_1RF---_0RC0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_0LE1RD_0RC1LB_1LF---_0LC0LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1775_23 : ~halts (TM_from_str "1RB0LA_1LC0RG_0LD0LC_0RE0RG_1RD0RF_1RG---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LG_0RD0RC_0LE0LG_1LD0LF_1LG---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1775_24 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RG_0LE1RF_1LA0RA_1LF0LD_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_0LD0LG_0RE1LF_1RA0LA_1RF0RD_0RA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.
