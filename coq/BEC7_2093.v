(* BEC7_2093.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2093) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2093_00 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LC0LD_0LF1LE_0RF1LG_---1RA_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2093_01 : ~halts (TM_from_str "1RB1LG_1RC1LF_1LD1LC_1RE0LC_1LA0RF_0RE1RD_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2093_02 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0RD_1RE1RD_1LF0RE_0LF0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0LD_1LE1LD_1RF0LE_0RF0RG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1011 *)
Lemma bec7_2093_03 : ~halts (TM_from_str "1RB1RA_0RC0RA_1RD1LG_1LE0RB_0LF1LE_1RC0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LA_1LD1RG_1RE0LB_0RF1RE_1LC0RE_1RF---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A E (@nil Sym) (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_2093_04 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD0RA_1LE1RC_1LB0LE_---0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LF_1LD0LA_1RE1LC_1RB0RE_---0RG_0RD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2093_05 : ~halts (TM_from_str "1RB1RA_1LC---_---1LD_1RE1RF_0RA1RD_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_---1RD_1LE1LF_0LA1LD_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2093_06 : ~halts (TM_from_str "1RB1RA_1LC0LE_---1LD_1RB0LD_0RF1RE_0RA1RG_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RE_---1RD_1LB0RD_0LF1LE_0LA1LG_1RA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2093_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE0LD_0LC1LB_1RF1LF_1LB1RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RE0RD_0RC1RB_1LF1RF_1RB1LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_2093_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA1LD_0RE0LD_0LA1RF_0RB1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA1RD_0LE0RD_0RA1LF_0LB1LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_2093_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA1LD_0RE0LD_0LF1RF_1RB1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA1RD_0LE0RD_0RF1LF_1LB1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_2093_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA1LD_0RE0LD_1LF1RF_1LD1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA1RD_0LE0RD_1RF1LF_1RD1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1;0] [1;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2093_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC0LC_1LB0RF_1LE1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC0RC_1RB0LF_1RE1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1111 *)
Lemma bec7_2093_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RA1LD_1LE0LF_1RF---_0LD1LG_1RG1LC") c0.
Proof. solve_becpos7_vm 1000%N 0%nat G A (@nil Sym) (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2093_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RF0LD_0LE1LB_0RC0LD_1LA1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LF0RD_0RE1RB_0LC0RD_1RA1LG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2093_14 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_0LA1RF_0RA1RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_0RA1LF_0LA1LG_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2093_15 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_---1RG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_---1LG_0RD0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2093_16 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF1RG_---1RA_1LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF1LG_---1LA_1RF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_2093_17 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0RG0RF_0RG---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0LG0LF_0LG---_1LB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_2093_18 : ~halts (TM_from_str "1RB1RA_1LC1LE_0RE1LD_1RB0LD_1LA0RF_---1RG_1RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_0LE1RD_1LB0RD_1RA0LF_---1LG_1LE1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_2093_19 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RA1LD_0LC0LD_0RB1RF_0RG---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LE_0LA1RD_0RC0RD_0LB1LF_0LG---_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2093_20 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD1RG_1RE1RD_1LB0RD_0LB1LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RF_1LD1LG_1LE1LD_1RB0LD_0RB1RE_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2093_21 : ~halts (TM_from_str "1RB1RA_1RC1LA_1RD0LG_1LE0RC_1RA0LF_0LE1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RA_1LD0RG_1RE0LC_1LA0RF_0RE1RD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_2093_22 : ~halts (TM_from_str "1RB1RA_1RC1LE_1LD0LC_0RA1LC_1RG1RF_1RE0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RE_1RD0RC_0LA1RC_1LG1LF_1LE0LF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2093_23 : ~halts (TM_from_str "1RB1RB_0LC0LG_1RC0RD_0RE1RD_1LF1RE_0LB0LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0RG_1LC0LD_0LE1LD_1RF1LE_0RB0RF_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_2093_24 : ~halts (TM_from_str "1RB1RB_0RC0RD_0RD---_1LE0RG_1LF0LE_0RA1RG_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LD_0LD---_1RE0LG_1RF0RE_0LA1LG_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E [1;1] [0;0] [1] [1] 5000%N. Qed.
