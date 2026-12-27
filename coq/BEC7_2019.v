(* BEC7_2019.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2019) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2019_00 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LG0LF_1LE1LE_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2019_01 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LD0RC_1RE---_0LG1RF_0LG0RB_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2019_02 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RC_0LD0LE_1RF1LA_1RG---_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD0LC_0RD0RE_1LF1RA_1LG---_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2019_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LA1LD_1RE1LG_1LA1LE_0RB1RF_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_2019_04 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1RA_1LE1LC_1RB1LF_1LG0LD_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=10 d1=11 *)
Lemma bec7_2019_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RG_1LE1RF_0LA1LA_1RD0RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0LG_1RE1LF_0RA1RA_1LD0LD_0RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F A A [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2019_06 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LD_0LF0LF_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2019_07 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RB_1LE0LE_0LA1LC_1RC1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LB_1RE0RE_0RA1RC_1LC1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2019_08 : ~halts (TM_from_str "1RB0LF_0LB1RC_1LD1RA_1RE1RD_1LA0RD_0LG1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB1LC_1RD1LA_1LE1LD_1RA0LD_0RG1RE_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2019_09 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RE1RD_1RE1RG_1LA0RC_0LA1LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_1LE1LD_1LE1LG_1RA0LC_0RA1RE_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2019_10 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RA0LD_0RB1LE_1LC1LG_1LA0LF_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2019_11 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RD1LC_1RE0RD_0LF0RD_1LA1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2019_12 : ~halts (TM_from_str "1RB0LF_0LC1LB_0RD0LD_1LE0RD_1RF0LG_---1RD_0LB1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2019_13 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD---_1LE1RC_0LA0LE_1RF0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1LD---_1RE1LC_0RA0RE_1LF0LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2019_14 : ~halts (TM_from_str "1RB0LF_0RC1LF_1RD---_1RE1LD_0LA0RE_0LG1LE_1RC0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=00 d1=01 *)
Lemma bec7_2019_15 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA---_0LE0RE_1LC0LD_0RG0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA---_0RE0LE_1RC0RD_0LG0LF_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E A [0;0] [1;1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_2019_16 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LD---_1RE1RD_1LA0RD_0LA1LE_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LG_0RD---_1LE1LD_1RA0LD_0RA1RE_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F E [1] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2019_17 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1RC_1LA0LD_1RA0RF_0RG0LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1LC_1RA0RD_1LA0LF_0LG0RD_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_2019_18 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RD0LC_0RE---_1LB1RF_1RD0RG_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_1LD0RC_0LE---_1RB1LF_1LD0LG_1LB0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2019_19 : ~halts (TM_from_str "1RB0LF_1LC1RB_0RD0LC_1LE1RG_1RA0RF_1RE1LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_0LD0RC_1RE1LG_1LA0LF_1LE1RC_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2019_20 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RC0LD_1LA0LG_0RB---_1LD1RF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2019_21 : ~halts (TM_from_str "1RB0LF_1LC1RG_---1RD_1RE1RD_1LA0RD_0LB1LE_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_---1LD_1LE1LD_1RA0LD_0RB1RE_0RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2019_22 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RC_1LE0LD_1RF0RA_0RC0RG_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1LC_1RE0RD_1LF0LA_0LC0LG_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2019_23 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RF1LE_0LG0LA_1RC1LA_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2019_24 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA0LD_1LA1LF_0RB0LC_0LE---_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat G E B [0] [0] [0;1] [0;1] 5000%N. Qed.
