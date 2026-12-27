(* BEC7_580.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 580) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_580_00 : ~halts (TM_from_str "1RB0LF_0LC0LG_1LE1LD_0LB---_1RF1LE_0RA0RF_1LB0RE") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_580_01 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1LA_1LE---_0LA1LC_0LG1LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_580_02 : ~halts (TM_from_str "1RB0LF_0RC1LG_1RD1LC_1RE1LD_0LA0RE_0LB1LE_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_580_03 : ~halts (TM_from_str "1RB0LF_1LB0LC_0RD---_1RE0RC_1LF1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_0LD---_1LE0LC_1RF1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_580_04 : ~halts (TM_from_str "1RB0LF_1LC---_1LD1RD_1LF1RE_0RD1RG_0LA0RC_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_1RD1LD_1RF1LE_0LD1LG_0RA0LC_0LD1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_580_05 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LD1LB_0LE0RD_1RA1LA_1RD1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_580_06 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RE0LD_0LC1LB_0RC1RF_1RA0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LE0RD_0RC1RB_0LC1LF_1LA0LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_580_07 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RD1LB_1LE0RD_1RF---_0LC0RG_0LE1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat B D G [1;0] [0;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_580_08 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LE0RD_0RB1RD_0LA0LE_0LG1RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_1RE0LD_0LB1LD_0RA0RE_0RG1LA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_580_09 : ~halts (TM_from_str "1RB0LF_1LC1RB_0LD0LC_1RE1RB_0RF---_1RG0RC_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_0RD0RC_1LE1LB_0LF---_1LG0LC_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_580_10 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1RG_1LE0RC_1RF0LF_0LA1LD_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1LD1LG_1RE0LC_1LF0RF_0RA1RD_1LD1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_580_11 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0RA_1LE1RD_1LF0LE_1RC0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD0LA_1RE1LD_1RF0RE_1LC0RE_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_580_12 : ~halts (TM_from_str "1RB0LF_1RC1LA_0LD1RE_1LB1LD_1RC0RE_1LD0LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat D E C [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_580_13 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB0LE_1RF0LC_1LA1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_580_14 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LB_1RF0LG_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_580_15 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0RG_1LE0RC_1LA---_1LE0LB_0LB1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=2 qL=- d1=10 *)
Lemma bec7_580_16 : ~halts (TM_from_str "1RB0LF_1RC1RA_0LD0LE_1LF1LE_0RG1LC_1LA0RA_1LF---") c0.
Proof. solve_becpos7_vm 1000%N 2%nat A B (@nil Sym) (@nil Sym) [1;1] [1;0] [1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_580_17 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD0LF_1RE0RE_1LC0RB_0LA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD0RF_1LE0LE_1RC0LB_0RA1RG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_580_18 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD---_1RE0LG_1LA0RD_0LA1LE_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD---_1LE0RG_1RA0LD_0RA1RE_0LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_580_19 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA1LD_0LE1LB_0RB0LF_1LA---_1LA1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_580_20 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1RE1LA_1RF0RB_1LB0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_580_21 : ~halts (TM_from_str "1RB0LG_0RC0RB_0LD1LF_1LE---_0LA0LB_1RB1LF_0LC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_580_22 : ~halts (TM_from_str "1RB0LG_0RC0RB_0LD1LF_1LE---_0LA0LD_1RB1LF_0LF1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_580_23 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0RA_1RE---_1LF1RE_0LG0LF_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LB_1LD0LA_1LE---_1RF1LE_0RG0RF_1RB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_580_24 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD1LG_1RE---_1LF1RE_1RB0LF_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_0LD1RG_1LE---_1RF1LE_1LB0RF_1RA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
