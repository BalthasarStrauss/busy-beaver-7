(* BEC7_1268.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1268) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1268_00 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RF_1RA1LE_1RG0RE_---1LF") c0.
Proof. solve_bec7_vm 1000%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1268_01 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LG0LD_1RE---_1LF0RG_0RF0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1268_02 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RC1LD_0LB1LE_1RA1LE_0LG0RG_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1268_03 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RD0LD_1LE0LG_0RB1LE_1RA1LF_1RC---") c0.
Proof. solve_bec7_vm 1000%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1268_04 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE1LE_0RB1LE_1RD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1268_05 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RD1LD_0LE1LF_0RB1LE_---1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1268_06 : ~halts (TM_from_str "1RB0RA_1LC1LG_0RE0LD_0LC1LB_1LB1RF_1RE1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0LE0RD_0RC1RB_1RB1LF_1LE1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1268_07 : ~halts (TM_from_str "1RB0RA_1LC1LG_1LF0LD_1LE---_1LC0LG_1RA1LF_0LB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1268_08 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD1LB_1LE0LE_1LF0LG_1RC1LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1268_09 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD1LC_0RE---_1RB0LF_1LG1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_1268_10 : ~halts (TM_from_str "1RB0RA_1LC1RG_---1RD_1LF1LE_1LC0LD_1RA1LD_0LF1RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat D A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1268_11 : ~halts (TM_from_str "1RB0RA_1RC0LC_0LD0RG_0RF1LE_1LG1LF_0LB---_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1268_12 : ~halts (TM_from_str "1RB0RA_1RC0LE_0LD0RG_0LB0LE_1LF1LE_1RG0LD_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=10 d1=10 *)
Lemma bec7_1268_13 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RG_0RF1LE_1LD0LE_1RA1RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD0LG_0LF1RE_1RD0RE_1LA1LF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1268_14 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD0LD_1RA1LC_1LG1LF_---0LE_1RC0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1268_15 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1RF_1LE1RG_1RB0LE_1LA0RD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1LF_1RE1LG_1LB0RE_1RA0LD_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1268_16 : ~halts (TM_from_str "1RB0RB_1LC0RB_0RD1RD_0LE1LD_1RA0LF_1LG0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1268_17 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LD0LD_1RE1LE_0LF---_0LG1LF_1RA0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F B G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1268_18 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RE0LE_1RG0RF_1RE0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1LE0RE_1LG0LF_1LE0LA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_1268_19 : ~halts (TM_from_str "1RB0RB_1LC1RG_0RD0LC_0LB1RE_1RF---_1LA0RC_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LG_0LD0RC_0RB1LE_1LF---_1RA0LC_1LB0RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B C C [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1268_20 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RD0LD_1LE1RF_0RA0LE_1RD0RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LG_1LD0RD_1RE1LF_0LA0RE_1LD0LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1268_21 : ~halts (TM_from_str "1RB0RC_1RC0LD_0LD0RA_0LF1LE_---1LC_1LG0RB_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1268_22 : ~halts (TM_from_str "1RB0RC_1RC1LE_0LD0RA_1LF0LE_1LB0RC_0LG---_1RC0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E A C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1268_23 : ~halts (TM_from_str "1RB0RC_1RC1RA_0RD0RG_1LE1RD_0LF0LE_1RB1LF_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LA_0LD0LG_1RE1LD_0RF0RE_1LB1RF_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_1268_24 : ~halts (TM_from_str "1RB0RD_0LC0RC_1RA1LC_1LE0LD_1RF0LD_0LC0RG_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat D G B [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.
