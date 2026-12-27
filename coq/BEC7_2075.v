(* BEC7_2075.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2075) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2075_00 : ~halts (TM_from_str "1RB1RF_1RC1LG_0RD1RA_1LE1RD_0LE0LA_0RG---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RG_0LD1LA_1RE1LD_0RE0RA_0LG---_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_2075_01 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD0RC_0RB1LE_1LD0LE_1RG0RE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD0LC_0LB1RE_1RD0RE_1LG0LE_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2075_02 : ~halts (TM_from_str "1RB1RF_1RC1RC_0RD1RG_1LE1RD_0LE1LA_1LE0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LC_0LD1LG_1RE1LD_0RE1RA_1RE0LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2075_03 : ~halts (TM_from_str "1RB1RF_1RC1RE_0RD---_0RE---_1LA0RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LE_0LD---_0LE---_1RA0LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2075_04 : ~halts (TM_from_str "1RB1RG_0LB0LC_1RD1LC_1RA0RE_1RF1RE_1LB0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB0RC_1LD1RC_1LA0LE_1LF1LE_1RB0LF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2075_05 : ~halts (TM_from_str "1RB1RG_0LC0RA_0RD1RC_1LE0RD_0LE0LF_1RA1RD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LA_0LD1LC_1RE0LD_0RE0RF_1LA1LD_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=10 *)
Lemma bec7_2075_06 : ~halts (TM_from_str "1RB1RG_0LC0RD_0RF1LD_0LE---_1LC0LD_1RG0RF_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LD_0LF1RD_0RE---_1RC0RD_1LG0LF_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0;0] [1;0] [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=10 *)
Lemma bec7_2075_07 : ~halts (TM_from_str "1RB1RG_0LC0RE_0RB1LD_1LC0LD_1LG1LF_1LE---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LE_0LB1RD_1RC0RD_1RG1RF_1RE---_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_2075_08 : ~halts (TM_from_str "1RB1RG_0LC1RE_1RB1LD_1LC0LF_0RE0RA_0RB0LD_0LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_2075_09 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1RD_1LB1RE_0RF1RE_1LD0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD1LD_1RB1LE_0LF1LE_1RD0LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2075_10 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_1LE1RB_0RF0LE_1LD1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD0LA_1RE1LB_0LF0RE_1RD1LB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2075_11 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_1LE0RA_0RF0LE_0LA---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD1LA_1RE0LA_0LF0RE_0RA---_0RC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2075_12 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA1RC_0RE---_0LF0LD_0LF0LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_1RA1LC_0LE---_0RF0RD_0RF0RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2075_13 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RC_0LD1LA_0RF1RC_---1RC_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1LC_0RD1RA_0LF1LC_---1LC_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2075_14 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1RC_0LE0LD_1RE0RF_1LD1RA_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RD1LC_0RE0RD_1LE0LF_1RD1LA_1RE1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2075_15 : ~halts (TM_from_str "1RB1RG_1LC0LB_1RE0RD_1LB1RD_---1RF_0RG1LA_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RB_1LE0LD_1RB1LD_---1LF_0LG1RA_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2075_16 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC0RA_1LB1RF_1RC1RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC0LA_1RB1LF_1LC1LC_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2075_17 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_0LE0RC_0RF0LD_1LB0RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE0RD_0RE0LC_0LF0RD_1RB0LB_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2075_18 : ~halts (TM_from_str "1RB1RG_1LC0RC_1LE0RD_1RC1RD_1RA0LF_0LE1LF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_1RE0LD_1LC1LD_1LA0RF_0RE1RF_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2075_19 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RD1RC_1LE0RC_1RA0LF_0LE1LF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_1LD1LC_1RE0LC_1LA0RF_0RE1RF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2075_20 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RF0LD_0LE0RD_1LB0LD_1RB1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LF0RD_0RE0LD_1RB0RD_1LB1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2075_21 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RD0LC_0LB0RE_1LF---_1RA0RB_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0LD0RC_0RB0LE_1RF---_1LA0LB_1RF0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_2075_22 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD---_1RF0RE_0LB1RD_1LG0RA_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD---_1LF0LE_0RB1LD_1RG0LA_0RF1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2075_23 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1RC_0LE0LD_1RF1LF_0RA0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD1LC_0RE0RD_1LF1RF_0LA0RD_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2075_24 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD0RC_0LD0LE_0RA1LF_1LE0RD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LE_1RD0LC_0RD0RE_0LA1RF_1RE0LD_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
