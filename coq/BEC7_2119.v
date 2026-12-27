(* BEC7_2119.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2119) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2119_00 : ~halts (TM_from_str "1RB---_0LC0LD_1LE1LD_0LB0RE_1RF1LE_0RA0RF_------") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2119_01 : ~halts (TM_from_str "1RB---_0LC0RA_1LE1LD_0LE1LA_1LF0LC_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2119_02 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_0RB0LE_1LA1RF_1LG0LF_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2119_03 : ~halts (TM_from_str "1RB---_0LC1RE_1LD1RC_0RB0LD_0RF---_1RC0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1RD1LC_0LB0RD_0LF---_1LC0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2119_04 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LF_0LE1LG_1RC1LE_1RB1LF_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2119_05 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RC_1LE0LE_0LF1LE_1LG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2119_06 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1LC_1RE0RD_0RF0RE_1LF0LG_1LB1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2119_07 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1LC_1RE0RD_1LF0RE_1LG0LA_0LB1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2119_08 : ~halts (TM_from_str "1RB---_1LB1LC_1LA1RD_1RE0LD_0RE1RF_1LG0RF_0LB1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=001 *)
Lemma bec7_2119_09 : ~halts (TM_from_str "1RB---_1LC---_1LD0LC_1RE1LB_0RF0RE_1LF1RG_0LD0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B E E [1] [0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2119_10 : ~halts (TM_from_str "1RB---_1LC---_1RE0LD_1LC0LB_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2119_11 : ~halts (TM_from_str "1RB---_1LC0LA_1LF0LD_0RE0LB_0LB0RG_1RG1LF_1RE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2119_12 : ~halts (TM_from_str "1RB---_1LC0LB_0RC1RD_0RG1RE_1LF1RG_1RD0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LC1LD_0LG1LE_1RF1LG_1LD0RB_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2119_13 : ~halts (TM_from_str "1RB---_1LC0LD_1LE1LD_0LB0RF_1LF---_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2119_14 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1LB_1RE---_1RF0LE_0RF1RB_1LC0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2119_15 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LC1RF_1LB0RD_1RE---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LE0RD_0RC1LF_1RB0LD_1LE---_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_2119_16 : ~halts (TM_from_str "1RB---_1LC1LF_1LA1LD_0LE0RF_1LC0LD_1RG1LF_1RE0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2119_17 : ~halts (TM_from_str "1RB---_1LC1LF_1LC0LD_1RE1LD_0RE0RB_0LG---_1RE0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2119_18 : ~halts (TM_from_str "1RB---_1LC1RB_---1LD_1LE0LE_0LF1LE_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2119_19 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_---0RF_1RB0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_---0LF_1LB0LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2119_20 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_0LG0RF_1RA0RG_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_0RG0LF_1LA0LG_1LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2119_21 : ~halts (TM_from_str "1RB---_1LC1RE_0RA1LD_1RE0RF_1RB1RC_1LG0RF_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0LA1RD_1LE0LF_1LB1LC_1RG0LF_0RG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2119_22 : ~halts (TM_from_str "1RB---_1RC0LE_1LC1RD_1LB0RD_1LA1LF_1RG0LC_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2119_23 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1RE_1LB1RD_0LD---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_0LD1LE_1RB1LD_0RD---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2119_24 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LF_0RE0LD_1LC1RE_1RA1RG_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RF_0LE0RD_1RC1LE_1LA1LG_1LB1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
