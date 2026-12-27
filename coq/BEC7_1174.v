(* BEC7_1174.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1174) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1174_00 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RE_0RG1RF_0LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=0001 *)
Lemma bec7_1174_01 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RE_1RA1LF_1LG1LE_1LC---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1174_02 : ~halts (TM_from_str "1RB0RA_1LC0LF_---1LD_1LE0RB_1RB0LG_1RA1LF_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1174_03 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RD1LD_0LB1LE_1RF---_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1174_04 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LE0LD_1RE1LG_1LE0LF_1RA1LF_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1174_05 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LE1LD_1LA1LG_1LE0LF_1RA1LF_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1174_06 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LF1LD_0LE1RB_1LB0LE_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1174_07 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LF1LD_1LE0LG_0LB---_1RA1LC_1RA0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1174_08 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LF1LD_0LE0LB_1LC0LG_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1174_09 : ~halts (TM_from_str "1RB0RA_1LC0RG_0LD0LB_1LE---_1LF1LE_1RG0LD_1RE1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1174_10 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF1LD_0LE---_1LB0RG_1RA1LF_0LD1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1174_11 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RD1LD_0LE1LF_1LB0LE_1RA1LF_---1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1174_12 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1LE0LF_1RB0LB_1LG0LG_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1174_13 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_1LE1LC_1LF1RG_1RE---_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_1RE1RC_1RF1LG_1LE---_1RA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1174_14 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE1LG_1LF1LC_0RB---_0LE0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1174_15 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RF1LD_0LE---_1LB0LG_1RA1LF_0RD0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1174_16 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE0LD_1LE1LF_1RA1LC_0LC1RG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1174_17 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RD1LB_1RA1LE_1LG0LF_0LC1LF_---1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=001 *)
Lemma bec7_1174_18 : ~halts (TM_from_str "1RB0RA_1RC0LA_1LD1RA_1LE0LD_1LB0LF_---0LG_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RA_1RD1LA_1RE0RD_1RB0RF_---0RG_1LE1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D E [0] [1] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1174_19 : ~halts (TM_from_str "1RB0RA_1RC0LG_0RD0RA_1LE---_1LF0LG_1RA1LE_0RG0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1174_20 : ~halts (TM_from_str "1RB0RA_1RC0RD_0LD0RA_0LF1LE_1LG1LD_0LB---_1LB0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1174_21 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD0RA_1RF0LE_---1LC_1LB0LG_0RD0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1174_22 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RG_0RF1LE_1LD0LE_1LA0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD0LG_0LF1RE_1RD0RE_1RA0LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=100 *)
Lemma bec7_1174_23 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD---_0LD1LE_1LF0LE_1RA1LG_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LF_0LD---_0RD1RE_1RF0RE_1LA1RG_1LF0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0;0] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1174_24 : ~halts (TM_from_str "1RB0RB_0LC1RB_1RF1RD_1LE0RD_0LE1LC_---1RG_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LB_1LF1LD_1RE0LD_0RE1RC_---1LG_1LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
