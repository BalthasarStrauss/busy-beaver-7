(* BEC7_273.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 273) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_273_00 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD---_1LE1RG_1RF1LC_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_273_01 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD0LG_1LE0LD_1LF1LC_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_273_02 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD1LG_1LE0LG_1RF0LC_1RA1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_273_03 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0LB_1LE0LC_1LF1LC_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_273_04 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD---_1LE0LD_1LG1LF_0LD0RE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_273_05 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD---_1LE0LD_1RG1LF_0LD0RE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_273_06 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RE_1RE1LF_1LG1RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_273_07 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_0RF---_1LG1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_273_08 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_1RE1LF_---1RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_273_09 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0LE_0RE1RF_0LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_273_10 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB---_1RA1LE_0RG0RF_0LD1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_273_11 : ~halts (TM_from_str "1RB0RA_1LC0LG_---1LD_0LE---_1RF1LE_1LE1RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_273_12 : ~halts (TM_from_str "1RB0RA_1LC0LG_---1LD_1RE1LE_0LG0LF_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_273_13 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE1RE_0RB1LE_1LE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_273_14 : ~halts (TM_from_str "1RB0RA_1LC0RF_---1LD_1LE0LE_1RF1LE_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_273_15 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD1LC_1LE0LD_1LF0LG_1RA1LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_273_16 : ~halts (TM_from_str "1RB0RA_1LC1LD_1LF1LD_0LE0RG_1LB0LD_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_273_17 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_0RE1LF_1RD1RE_---1LG_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_0LE1RF_1LD1LE_---1RG_0LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_273_18 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LA0LD_1LB0LC_1RB0RF_0LC0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LE_1RA0RD_1RB0RC_1LB0LF_0RC0LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_273_19 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_1RC0LB_1RA1LE_0LD0RG_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_273_20 : ~halts (TM_from_str "1RB0RA_1RC---_0LD0RA_1RE1LD_1LF0LE_1LG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_273_21 : ~halts (TM_from_str "1RB0RA_1RC---_1LD0LE_0LG0LC_1RF1LE_0RC0RF_0LA1LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_273_22 : ~halts (TM_from_str "1RB0RA_1RC0LE_0LC1LD_1RF1LE_0LB0RG_1RA1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_273_23 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD1RG_1LE0RD_0LE1LA_0LB1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RF_1RD1LG_1RE0LD_0RE1RA_0RB1RB_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_273_24 : ~halts (TM_from_str "1RB0RA_1RC0RD_0LD0RG_0LB0LE_1LF1LE_1RG0LD_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
