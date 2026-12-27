(* BEC7_1389.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1389) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1389_00 : ~halts (TM_from_str "1RB---_0LB0RC_1LD0RG_1RE0LD_0RF1RE_1LC0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1RD0LG_1LE0RD_0LF1LE_1RC0LG_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=10 d1=01 *)
Lemma bec7_1389_01 : ~halts (TM_from_str "1RB---_0LB1LC_1LD1RF_0LE0RA_0RA0LD_0RC1RG_0RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1RD1LF_0RE0LA_0LA0RD_0LC1LG_0LC0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F E E [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1389_02 : ~halts (TM_from_str "1RB---_0LC0LD_1LE1LD_0LB0RF_1RF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1389_03 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_0LE1LD_0RB0LF_1LB1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1389_04 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RC_0RE0LD_1LC1RB_1RE0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1RD1LC_0LE0RD_1RC1LB_1LE0LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=4 qL=- d1=0011 *)
Lemma bec7_1389_05 : ~halts (TM_from_str "1RB---_0LC0RF_1LE0LD_0RB0RD_0LF1LG_1RD1LB_0LA1RF") c0.
Proof. solve_becpos7_vm 1000%N 4%nat C F (@nil Sym) (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=0011 *)
Lemma bec7_1389_06 : ~halts (TM_from_str "1RB---_0LC1RE_1LA1LD_0LB1LF_1RB0RE_1LG0LF_1LC1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F E B [0] [1] [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1389_07 : ~halts (TM_from_str "1RB---_0LC1RG_0RD1RC_1LE0RC_0LE0LF_1RA1RD_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_0LD1LC_1RE0LC_0RE0RF_1LA1LD_0LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1389_08 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RC_0LD0LE_1LF0RA_1RG0LE_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1RD0LC_0RD0RE_1RF0LA_1LG0RE_1LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=11 *)
Lemma bec7_1389_09 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_1LE0LC_0LF1LE_1RA1LG_0RE1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1389_10 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LB_1LE1RC_1RB0LF_1LD0LF_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1LD0RB_1RE1LC_1LB0RF_1RD0RF_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1389_11 : ~halts (TM_from_str "1RB---_0RC1LD_0RD1RF_1LE0RC_0LA1LB_1RD0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1389_12 : ~halts (TM_from_str "1RB---_0RC1RB_0LD0RB_1LE0RG_0LG1LF_0LE0RD_0RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1389_13 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RD_1LE1RF_1RB0LE_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LD_1RE1LF_1LB0RE_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1389_14 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RA_1LB0LE_0RC1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LA_1RB0RE_0LC1LG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1389_15 : ~halts (TM_from_str "1RB---_1LB1RC_0RF0LD_0LC1LE_1LC0RG_1RA0LF_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_0LF0RD_0RC1RE_1RC0LG_1LA0RF_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1389_16 : ~halts (TM_from_str "1RB---_1LC0LD_1LE1LA_0LB1LB_1RF1LE_0RG0RF_0LA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1389_17 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_0LE1RG_1RF1LE_1RA0RD_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_0RE1LG_1LF1RE_1LA0LD_0LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1389_18 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_1RE0LD_0RF1RB_1RF0LG_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_1LE0RD_0LF1LB_1LF0RG_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1389_19 : ~halts (TM_from_str "1RB---_1LC0RE_1RG1LD_1LA1LB_0RB1RF_1RB0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1389_20 : ~halts (TM_from_str "1RB---_1LC0RF_0RF1LD_1LE1RD_1LC0LE_1RA0RG_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LF1RD_1RE1LD_1RC0RE_1LA0LG_1RA1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1389_21 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_1RE0LD_0LF0LG_0LB0RG_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_1LE0RD_0RF0RG_0RB0LG_0LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1389_22 : ~halts (TM_from_str "1RB---_1LC0RG_1RD1RD_1LE1RC_0RG0LF_0LD0LE_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LD1LD_1RE1LC_0LG0RF_0RD0RE_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1389_23 : ~halts (TM_from_str "1RB---_1LC1LB_0LD1LA_1RE0LD_0RE0RF_1LG1RF_1LA0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1389_24 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1RC_1RE0LD_0LF1RF_0LB0RG_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RD1LC_1LE0RD_0RF1LF_0RB0LG_0LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
