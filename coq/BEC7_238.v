(* BEC7_238.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 238) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_238_00 : ~halts (TM_from_str "1RB0LF_1LC0RA_---0LD_0LE0LA_0RF0LD_0RG1RE_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_---0RD_0RE0RA_0LF0RD_0LG1LE_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_238_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LD1LC_1RE0LG_0RB1RA_1LA1LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B E [1] [0] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_238_02 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD1LB_0RE0LD_0LF1RF_0RB1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_1RD1RB_0LE0RD_0RF1LF_0LB1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_238_03 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LF1LD_0LE1LB_0RF---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_238_04 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RF1LD_1LE1LB_0RA---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_238_05 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RF0LE_1LA1LC_0RA1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_238_06 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LA---_1LE0LG_1RG1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_238_07 : ~halts (TM_from_str "1RB0LF_1RC1LF_1LD0LG_1LA1LE_0RC0RE_---1LB_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_238_08 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0LG_1LA1LD_1LA0RE_0LD1LC_---1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_238_09 : ~halts (TM_from_str "1RB0LG_1LB0RC_0RB0LD_0LE0LF_0RF1LE_1RG1RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_238_10 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RE0LD_0LC1LB_1LF1RA_1RG---_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LE0RD_0RC1RB_1RF1LA_1LG---_0LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_238_11 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_1LB1LB_1RD---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_238_12 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA1LD_1LE1LB_0RB---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=01 *)
Lemma bec7_238_13 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RD0LC_1LB1RE_---1RF_0RB0RD_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0LD0RC_1RB1LE_---1LF_0LB0LD_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=10 d1=01 *)
Lemma bec7_238_14 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RD0LC_1LB1RE_---1RF_0RB0RD_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0LD0RC_1RB1LE_---1LF_0LB0LD_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_238_15 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD0LB_1RE---_1RF1RE_1LA0RE_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_0LD0RB_1LE---_1LF1LE_1RA0LE_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_238_16 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB0LE_1RF0RC_1LA---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_238_17 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_1LE1RF_0LD1LC_0LB0LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_238_18 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE1RE_1LA0LF_0RA1LD_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_238_19 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1RC_1LA0LD_0RF0LE_1RA0RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1LC_1RA0RD_0LF0RE_1LA0LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_238_20 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LF0RD_1LG1RB_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_238_21 : ~halts (TM_from_str "1RB0RA_0LC0LG_---1LD_0LE0LD_1LF0LC_1RA1LF_1RF0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_238_22 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LF1LD_0RE0LB_0LC1LE_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_238_23 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LF1LD_0RE0LE_0LC1LB_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_238_24 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE1LG_1LF0LD_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
