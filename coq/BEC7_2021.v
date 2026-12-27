(* BEC7_2021.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2021) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2021_00 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RC1LD_0LB1RE_1RA1LE_0LG0RE_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_2021_01 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB0RG_1RA1LE_1RG0RE_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2021_02 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RF0LD_1LE1LG_0RB1LE_1RA1LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2021_03 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF0RD_1LE1LD_0LB---_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_2021_04 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE1LD_0LB---_0RE1LF_1RA1LF_0LB0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2021_05 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF1LD_0LE0LB_1LC0LD_1RA1LF_---1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2021_06 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_0LE1RG_0RF0LD_1LB0RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_0RE1LG_0LF0RD_1RB0LD_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_2021_07 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_1LE1LC_1LF1RE_1LA0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_1RE1RC_1RF1LE_1RA0RG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2021_08 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_0LE0LE_1LC0LD_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2021_09 : ~halts (TM_from_str "1RB0RA_1LC1RB_0LD0LC_0LE0RA_1RE0RF_1LD1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LB_0RD0RC_0RE0LA_1LE0LF_1RD1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2021_10 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE0LD_1LE1LF_1RA1LC_0LG0RA_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2021_11 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD1LC_1LE1LG_1RF---_1RA1LF_1RB0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2021_12 : ~halts (TM_from_str "1RB0RA_1RC0RC_0LD1LG_0LF0LE_---1LC_1LG0LF_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2021_13 : ~halts (TM_from_str "1RB0RA_1RC1LD_0LB0LF_1RE0LC_1RA1LE_---0LG_0LB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2021_14 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LD1LC_1RA0LE_1LG0LF_0RC0RA_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2021_15 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RD1RC_1LE0RD_0LE0LF_1RA1LF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LG_1LD1LC_1RE0LD_0RE0RF_1LA1RF_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2021_16 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RD1LC_1RE0RD_1LF1LA_1RC0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2021_17 : ~halts (TM_from_str "1RB0RC_1LC1LG_1LD0LB_1RE1LD_1RF0RE_0LF0LA_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2021_18 : ~halts (TM_from_str "1RB0RC_1RC---_0LD0RA_1LG0LE_0LF1LE_1RG1RD_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2021_19 : ~halts (TM_from_str "1RB0RC_1RC1LF_1LD0LG_0LE0LD_1RE0RB_0RA---_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RF_1RD0RG_0RE0RD_1LE0LB_0LA---_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2021_20 : ~halts (TM_from_str "1RB0RD_0LC0RC_---1LD_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LC_---1RD_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_2021_21 : ~halts (TM_from_str "1RB0RD_0LC1RE_0RD1LC_1RA0LB_0RF0RE_1RG---_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LE_0LD1RC_1LA0RB_0LF0LE_1LG---_0LB1LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2021_22 : ~halts (TM_from_str "1RB0RD_0RC0RD_1LA1RG_1LE0RD_0LE1LF_1RF1RB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LD_1RA1LG_1RE0LD_0RE1RF_1LF1LB_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2021_23 : ~halts (TM_from_str "1RB0RD_0RC1RA_1LB1RC_1LE0RG_1LF1RE_1LB0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LA_1RB1LC_1RE0LG_1RF1LE_1RB0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=1 *)
Lemma bec7_2021_24 : ~halts (TM_from_str "1RB0RD_1LC---_1LD1RA_1RE0LB_1LF0RE_0LF0RG_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1RD1LA_1LE0RB_1RF0LE_0RF0LG_1LD1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [0;0] [0;0] [1] [0] 5000%N. Qed.
