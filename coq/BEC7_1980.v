(* BEC7_1980.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1980) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_1980_00 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD0RB_1LE0RD_0LE1LF_1LA0RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LG_1RD0LB_1RE0LD_0RE1RF_1RA0LE_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1980_01 : ~halts (TM_from_str "1RB1RE_0LC1LD_1RA0LB_1LC0RE_1RD1RF_1RD1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RD_1LA0RB_1RC0LE_1LD1LF_1LD1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1980_02 : ~halts (TM_from_str "1RB1RE_0RC1LC_1LD1LG_0RA---_0LF0RE_0LA1LA_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=11 *)
Lemma bec7_1980_03 : ~halts (TM_from_str "1RB1RE_0RC1RB_0LD1LD_1RE0LD_1LC0RF_1RG1RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_0RD1RD_1LE0RD_1RC0LF_1LG1LA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1980_04 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1RF_1LE0RE_1RB0LE_---1RG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1LF_1RE0LE_1LB0RE_---1LG_0RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=4 qL=- d1=0110 *)
Lemma bec7_1980_05 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LD1RE_0LE0LD_0RA0LC_0RG0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LF_1RD1LE_0RE0RD_0LA0RC_0LG0RA_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 4%nat B E (@nil Sym) (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1980_06 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_1LB1RD_0RF1RG_---1RG_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_1RB1LD_0LF1LG_---1LG_0RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1980_07 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC1LD_1RA1LD_---0RF_1LG1RF_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC1RD_1LA1RD_---0LF_1RG1LF_1LF1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1980_08 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RE0LD_0LC1LB_0RB1RA_1RB1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1LE0RD_0RC1RB_0LB1LA_1LB1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1980_09 : ~halts (TM_from_str "1RB1RE_1LC1RB_0RD0LC_0LB1RE_1LA0RF_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_0LD0RC_0RB1LE_1RA0LF_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1980_10 : ~halts (TM_from_str "1RB1RE_1RC---_0RD1RC_1LE1RD_0LF0LE_1RG1LF_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_0LD1LC_1RE1LD_0RF0RE_1LG1RF_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1980_11 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RG_1LA1RD_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LG_1RA1LD_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1980_12 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1RA_1LE1RD_0RF0LE_0LD1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1LA_1RE1LD_0LF0RE_0RD1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1980_13 : ~halts (TM_from_str "1RB1RE_1RC1LB_0LD0RD_1LA1RD_1LF0RE_0LF1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RB_0RD0LD_1RA1LD_1RF0LE_0RF1RG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1980_14 : ~halts (TM_from_str "1RB1RE_1RC1RA_1LD0RC_0LD1LA_1RF1LE_---0RG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LA_1RD0LC_0RD1RA_1LF1RE_---0LG_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1980_15 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD1RC_1LE0LD_0RA0RG_1RD---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD1LC_1RE0RD_0LA0LG_1LD---_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1980_16 : ~halts (TM_from_str "1RB1RE_1RC1RF_1RD0LG_0LD1LA_1LD0RE_0RG---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_1LD0RG_0RD1RA_1RD0LE_0LG---_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1980_17 : ~halts (TM_from_str "1RB1RE_1RC1RG_0LD1RA_0LD0LA_1LD0RF_0RE1RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_0RD1LA_0RD0RA_1RD0LF_0LE1LF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1980_18 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LD1LB_1LE1LC_1RF1LE_0RA0RF_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1980_19 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RA1RD_1LE0RD_0LE1LC_0RB0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LB_1LA1LD_1RE0LD_0RE1RC_0LB0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1980_20 : ~halts (TM_from_str "1RB1RF_0LC1RD_---1LD_1LE0LD_1LF0LG_1RA0LB_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LD_---1RD_1RE0RD_1RF0RG_1LA0RB_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1980_21 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RC_0LD0LE_1RA1LE_0RG0RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LC_0RD0RE_1LA1RE_0LG0LG_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1980_22 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LA1RC_1RE1RD_1RC---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RD_1RA1LC_1LE1LD_1LC---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1980_23 : ~halts (TM_from_str "1RB1RF_0RC0RF_1LD1RB_1LE1RD_0RC0LE_1RG0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LF_1RD1LB_1RE1LD_0LC0RE_1LG0LA_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1980_24 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RC_1RD1LE_---1RF_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LC_1LD1RE_---1LF_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
