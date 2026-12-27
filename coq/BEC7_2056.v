(* BEC7_2056.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2056) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2056_00 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0LD_0RF0RA_1RG0LF_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0RD_0LF0LA_1LG0RF_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2056_01 : ~halts (TM_from_str "1RB---_1LC1RB_1LG1LD_1LA0LE_1LF1LE_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2056_02 : ~halts (TM_from_str "1RB---_1LC1RB_1RB1LD_1LA0LE_1LF1LE_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_2056_03 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LC_0LE0RD_0RC1LF_1RG1LD_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LD0RC_0RE0LD_0LC1RF_1LG1RD_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_2056_04 : ~halts (TM_from_str "1RB---_1LC1RE_1LA0LD_1LC0LD_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_2056_05 : ~halts (TM_from_str "1RB---_1RC0LE_0LD1RD_1LB0LC_1LA0RF_0RG0RF_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0RD1LD_1RB0RC_1RA0LF_0LG0LF_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D C [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2056_06 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RC_0LD0LB_1LF1RF_0RG0LE_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LC_0RD0RB_1RF1LF_0LG0RE_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2056_07 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RB_1LE0LD_1RF1LG_0RG0RD_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LB_1RE0RD_1LF1RG_0LG0LD_1LC0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_2056_08 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RG_1LE1RD_1LF0LE_0RC1LF_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LG_1RE1LD_1RF0RE_0LC1RF_0LB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2056_09 : ~halts (TM_from_str "1RB---_1RC0RB_0LD1RG_0LF0LE_1LD1RD_0LG1LF_1RA1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2056_10 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_1LE0LE_0RF0LD_1RG1RA_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RF_1RE0RE_0LF0RD_1LG1LA_1RE1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2056_11 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_1LE0LD_0LF1LD_1LA1RG_0RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RG_1RE0RD_0RF1RD_1RA1LG_0LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_2056_12 : ~halts (TM_from_str "1RB---_1RC0RE_0LD1RG_0LF1RE_0RC0LC_1LB1LF_0LA0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G C [1;0] [1;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2056_13 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LC_0RE1LC_1RG1RA_1RG0RE_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RC_0LE1RC_1LG1LA_1LG0LE_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2056_14 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_1RF0LE_0LD1LC_0LA1RG_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LB_1LF0RE_0RD1RC_0RA1LG_1LC1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_2056_15 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RG1RE_1LF0LE_1LA0LG_0LA1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_2056_16 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LA_0LE0RC_1LE1RB_0LB1LG_0RB0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=01 *)
Lemma bec7_2056_17 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0LA_0LE0RC_1LE1LF_0LB0LG_0LB1LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat G D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_2056_18 : ~halts (TM_from_str "1RB---_1RC1RA_0LD1RD_0RF1LE_0LD0LE_1RB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_0RD1LD_0LF1RE_0RD0RE_1LB0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2056_19 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_1RF0LE_0LD1LE_0RC1RG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_1LF0RE_0RD1RE_0LC1LG_0LA1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2056_20 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RB_0LE1LE_1LF1LE_1RB0LD_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2056_21 : ~halts (TM_from_str "1RB0LA_0LC---_---1LD_1RE0RF_1LG1RF_0RD0LG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_---1RD_1LE0LF_1RG1LF_0LD0RG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_2056_22 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD1RB_0LD1LA_1RF1LC_1RG1RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD1LB_0RD1RA_1LF1RC_1LG1LE_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_2056_23 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD0LC_1RE1LC_1RF0RE_1LA1RB_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2056_24 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD0RE_1LA0LD_1RF---_1LD0RG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RG_0RD0LE_1RA0RD_1LF---_1RD0LG_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
