(* BEC7_1199.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1199) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1199_00 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA1LD_1LC0LF_1RC0RE_0RA0LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1199_01 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LD1LC_1RA0LA_1LF0LE_1LG---_0RD0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1199_02 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RE0LD_0LC1LC_1RF1RG_0RA1RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1LE0RD_0RC1RC_1LF1LG_0LA1LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1199_03 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RG0RF_1LB1RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LG0LF_1RB1LE_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1199_04 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_1LF---_0RG0LA_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_1RF---_0LG0RA_1LD0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1199_05 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1LC_0RA0LG_0LE0RE_---1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C A B [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1199_06 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0RD_1LA1RG_1LF1RE_0LA0LF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1LD0LD_1RA1LG_1RF1LE_0RA0RF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1199_07 : ~halts (TM_from_str "1RB0RE_1RC1LA_0RD0RG_1LA0LB_1LF1RE_0LA0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RA_0LD0LG_1RA0RB_1RF1LE_0RA0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1199_08 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD---_1RC1LA_1LF1RE_0RG0LF_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LA_1RD---_1LC1RA_1RF1LE_0LG0RF_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1199_09 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD0RB_1LA---_1LF1RE_0LA0LF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_1LD0LB_1RA---_1RF1LE_0RA0RF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1199_10 : ~halts (TM_from_str "1RB0RF_0LC---_1RD1LC_1RA0LE_1LD1LE_0RA1RG_1RD1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=001 *)
Lemma bec7_1199_11 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RG_1LE0LD_1RA1LC_1RC1RG_1LD1RA") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C G (@nil Sym) (@nil Sym) [1;0;1] [0;0;1] [1;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1199_12 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD---_1LE1LG_1RA0LD_0RA1RE_0RB1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1199_13 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA0LC_1RE1RG_0LA1RE_1LC1RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA0RC_1LE1LG_0RA1LE_1RC1LF_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1199_14 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RE_1LE---_1LA1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LE_1RE---_1RA1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1199_15 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RE1LD_1LB0RA_1RG1RC_---0LB_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0LE1RD_1RB0LA_1LG1LC_---0RB_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1199_16 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LB0LC_1RB---_1LG0RG_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_1RB0RC_1LB---_1RG0LG_1RA1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1199_17 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE1LD_0RA1LB_---0RG_0RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE1RD_0LA1RB_---0LG_0LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1199_18 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_---0RA_1RG1RA_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_---0LA_1LG1LA_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1199_19 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_0LF0RA_1RG1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_0RF0LA_1LG1LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1199_20 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RE1RF_0RA1RE_1RA0LG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LE1LF_0LA1LE_1LA0RG_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1199_21 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LC1LD_1RD1RE_0RG1LA_1LC0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RC1RD_1LD1LE_0LG1RA_1RC0LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1199_22 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RC_0LE0LD_0RF0LC_0RG---_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LC_0RE0RD_0LF0RC_0LG---_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1199_23 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD0RB_1RB0LE_0LG1LC_0LA1RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LF_1RD0LB_1LB0RE_0RG1RC_0RA1LD_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E G [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1199_24 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD---_0LD0LE_1RA1LE_1RG1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LG_0RD---_0RD0RE_1LA1RE_1LG1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
