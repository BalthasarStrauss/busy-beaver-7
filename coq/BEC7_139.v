(* BEC7_139.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 139) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_139_00 : ~halts (TM_from_str "1RB---_1LC0RG_1RD1RC_1LE0RD_0LE0LF_0LC1LG_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LD1LC_1RE0LD_0RE0RF_0RC1RG_0LB1RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_139_01 : ~halts (TM_from_str "1RB---_1LC1LC_1LF0RD_0RC1RE_1RC0LG_0LA1LB_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_139_02 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_0RE1LE_1RF1RG_0RE0RG_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_0LE1RE_1LF1LG_0LE0LG_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_139_03 : ~halts (TM_from_str "1RB---_1LC1RA_0RE0LD_1LE0LC_0RF1RG_0LA1LC_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LE0RD_1RE0RC_0LF1LG_0RA1RC_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_139_04 : ~halts (TM_from_str "1RB---_1LC1RA_0RE1LD_1RE0RF_1RB1RC_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LE1RD_1LE0LF_1LB1LC_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_139_05 : ~halts (TM_from_str "1RB---_1LC1RA_1LD0LC_1RE0LD_1RG0RF_1RF0RA_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RD0RC_1LE0RD_1LG0LF_1LF0LA_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_139_06 : ~halts (TM_from_str "1RB---_1LC1RB_0LG1RD_1LE0RD_0LE0LF_1LA0RB_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RG1LD_1RE0LD_0RE0RF_1RA0LB_1LG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_139_07 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LE1RE_1LC0RF_1RA0RG_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RE1LE_1RC0LF_1LA0LG_0RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_139_08 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RD1RE_0RF1RB_0RG0LA_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LD1LE_0LF1LB_0LG0RA_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_139_09 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE1LB_1RG0RF_1LE0RC_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE1RB_1LG0LF_1RE0LC_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_139_10 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_1RE1LF_1RF1RE_1LD1LB_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_1LE1RF_1LF1LE_1RD1RB_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_139_11 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_1LB0LD_0RA0RF_0RA1RC_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1LE0RD_1RB0RD_0LA0LF_0LA1LC_1LB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=11 d1=11 *)
Lemma bec7_139_12 : ~halts (TM_from_str "1RB---_1RC0LB_1LD1RF_1LA1LE_1LB1LD_1LG0RF_1RC1LE") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_139_13 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RG_0LE0RG_1LF0LB_1LC1LE_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LG_0RE0LG_1RF0RB_1RC1RE_1LA1LC")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_139_14 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RG_0LE1RC_1LF0LB_0LB1LE_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LG_0RE1LC_1RF0RB_0RB1RE_1LA0LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_139_15 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RF_1RB1LB_0LB0LA_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_139_16 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RB_1LE1RD_0LF0LE_0RB0LG_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_0LD0LB_1RE1LD_0RF0RE_0LB0RG_1RF0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_139_17 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RG_1LE1RD_0RF0LE_0LD1RG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LG_1RE1LD_0LF0RE_0RD1LG_0LB0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_139_18 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_0RE0LD_0LF1RF_0RG0RA_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_0LE0RD_0RF1LF_0LG0LA_0RC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_139_19 : ~halts (TM_from_str "1RB---_1RC0RB_0LD0LE_1LB1LC_0LF0LA_1RG0LF_0RG1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_139_20 : ~halts (TM_from_str "1RB---_1RC0RD_0LD0LE_0LF1LC_1RD0LA_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_139_21 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RF_1LE1RD_1LB0LE_0LG0LC_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LF_1RE1LD_1RB0RE_0RG0RC_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_139_22 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA0RE_0LF0LF_1LG0LF_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_139_23 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_1RB1RE_1LF0LE_1LG0LG_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_139_24 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE0LG_0LF1RF_1RD1LF_1RC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.
