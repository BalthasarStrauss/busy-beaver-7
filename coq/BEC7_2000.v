(* BEC7_2000.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2000) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2000_00 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0RG_1RA0RF_1LG1RD_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0LG_1LA0LF_1RG1LD_0LF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_2000_01 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RD_1LB0RD_1LA1LF_1LG0LC_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2000_02 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RF_0RA1LB_0LB0RD_1LB0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LF_0LA1RB_0RB0LD_1RB0LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_2000_03 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1RE_0LE0RA_0LF0RE_0RA0LG_1LB1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_2000_04 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RA_0RC1LE_1LD0LE_1RG0RF_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LA_0LC1RE_1RD0RE_1LG0LF_1RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_2000_05 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_0LD0LE_0RG0LF_1LE1RC_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LC_0RD0RE_0LG0RF_1RE1LC_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D F [1;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2000_06 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RB_1RE0LE_0RF0LD_1LG1RB_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LB_1LE0RE_0LF0RD_1RG1LB_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2000_07 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA0RE_0LF1RE_1LG0LF_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2000_08 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LG0LB_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_2000_09 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_0LE0LA_1LE0LF_1LA0LG_1RG1LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2000_10 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE1RD_1RD1LF_1LA0LG_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_2000_11 : ~halts (TM_from_str "1RB---_1RC1RA_0LD1RF_0RA1LE_0LF0LE_0RG1LE_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_0RD1LF_0LA1RE_0RF0RE_0LG1RE_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=0001 *)
Lemma bec7_2000_12 : ~halts (TM_from_str "1RB---_1RC1RF_1RD1LE_1LE1RA_1LF0LE_0RB0RG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1LD1RE_1RE1LA_1RF0RE_0LB0LG_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A E E (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_2000_13 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RF_0RA1LE_0LD0LE_0RG---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_0RD1LF_0LA1RE_0RD0RE_0LG---_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2000_14 : ~halts (TM_from_str "1RB0LA_0LC---_0RD1LD_1RE0RG_1LF1RC_1LA1RF_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_0LD1RD_1LE0LG_1RF1LC_1RA1LF_0LD0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=10 *)
Lemma bec7_2000_15 : ~halts (TM_from_str "1RB0LA_0LC---_1RE1RD_1RC1LE_0LF0RG_1LD1LA_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1LE1LD_1LC1RE_0RF0LG_1RD1RA_1RF0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2000_16 : ~halts (TM_from_str "1RB0LA_0LC0LF_0RD1RC_1LE1RF_1LA0RA_---1RG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RF_0LD1LC_1RE1LF_1RA0LA_---1LG_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2000_17 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RE0RD_1LE1RF_1LA1RE_1RC0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_1LE0LD_1RE1LF_1RA1LE_1LC0LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2000_18 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RD1LC_1RE0RB_0RF---_1RG1LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1LD1RC_1LE0LB_0LF---_1LG1RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2000_19 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LA1RC_1LE0LD_1RF0RC_1RG0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RD_1RA1LC_1RE0RD_1LF0LC_1LG0LF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2000_20 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RD_1RE1RF_1LE1LA_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LD_1LE1LF_1RE1RA_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2000_21 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RE_1LA1RG_---1LF_1RD0RA_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LE_1RA1LG_---1RF_1LD0LA_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2000_22 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LC_1LB1RF_1LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RC_1RB1LF_1RD0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2000_23 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RB_---1RF_0LF0RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LB_---1LF_0RF0LG_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_2000_24 : ~halts (TM_from_str "1RB0LA_1LB0LC_1LA0RD_0RE1RG_1LC1RF_1RD0RC_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB0RC_1RA0LD_0LE1LG_1RC1LF_1LD0LC_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.
