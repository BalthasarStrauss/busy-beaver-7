(* BEC7_1114.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1114) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1114_00 : ~halts (TM_from_str "1RB---_0LC0LB_1RD1LC_1RG0RE_0RF1RE_1LB1RF_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1LD1RC_1LG0LE_0LF1LE_1RB1LF_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1114_01 : ~halts (TM_from_str "1RB---_0LC0RA_0LG1LD_1RE0LD_0RE1LF_0RB0LF_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1114_02 : ~halts (TM_from_str "1RB---_0LC0RB_0RE1LD_1LE0LG_1RF1RC_1RB1LF_0LD0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1114_03 : ~halts (TM_from_str "1RB---_0LC1RD_0RE1RD_1RC0RG_1LF1RC_0LG1LF_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LD_0LE1LD_1LC0LG_1RF1LC_0RG1RF_0LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C G G (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1114_04 : ~halts (TM_from_str "1RB---_0LC1RF_0RC0RD_1LE1RD_1LA0LF_1LG1LF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1114_05 : ~halts (TM_from_str "1RB---_0LC1RG_1RE1LD_1LC0LG_1RF0RE_1RA1RE_1LC0LB") c0.
Proof. solve_bec7_vm 1000%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1114_06 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LB_1RE0RC_1LF0RG_0LB1LB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RB_1LE0LC_1RF0LG_0RB1RB_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=011 *)
Lemma bec7_1114_07 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LD_1LE0LC_1LA1LC_0RG1LG_1RB0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1114_08 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RF_1LE1RD_1RB0LE_1LA0RF_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LF_1RE1LD_1LB0RE_1RA0LF_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1114_09 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RC_0LD0LE_1LF1LD_0RG1RB_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LC_0RD0RE_1RF1RD_0LG1LB_0RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=4 qL=- d1=0110 *)
Lemma bec7_1114_10 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RG_0LE0LD_0RA0LC_0RG0RA_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LG_0RE0RD_0LA0RC_0LG0LA_0LD0LD")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 4%nat B E (@nil Sym) (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1114_11 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RC_0LD1LE_0LF1RG_1RF1RD_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD0LC_0RD1RE_0RF1LG_1LF1LD_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1114_12 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RG_1LE0LB_1RA0LF_0LE0LB_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LG_1RE0RB_1LA0RF_0RE0RB_0LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1114_13 : ~halts (TM_from_str "1RB---_1LB1RC_0RA0RD_0LE0RC_0RF1LE_1RG0LD_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_0LA0LD_0RE0LC_0LF1RE_1LG0RD_1LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1114_14 : ~halts (TM_from_str "1RB---_1LC---_1LF1LD_1RE0LD_0RE0RC_0LG0LA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1114_15 : ~halts (TM_from_str "1RB---_1LC0LB_0RE0LD_1LB1RE_1RD0RF_1RG1RA_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LE0RD_1RB1LE_1LD0LF_1LG1LA_0LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1114_16 : ~halts (TM_from_str "1RB---_1LC0LD_1LF0LD_1RE1LD_0RC0RE_0LG1LA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1114_17 : ~halts (TM_from_str "1RB---_1LC0RA_0LC1LD_1LE0RF_0RE1RD_0RA0RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0RC1RD_1RE0LF_0LE1LD_0LA0LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1114_18 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_1RF0RG_1RB1RA_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_1LF0LG_1LB1LA_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1114_19 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_0RE1LF_0RG1RD_0RF1LA_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_0LE1RF_0LG1LD_0LF1RA_0RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1114_20 : ~halts (TM_from_str "1RB---_1LC0RE_0RD1RC_1LE1RB_1LF0RG_1RC0LF_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0LD1LC_1RE1LB_1RF0LG_1LC0RF_1LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1114_21 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_1RE0LD_0LF1RB_0LB0RG_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_1LE0RD_0RF1LB_0RB0LG_0LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1114_22 : ~halts (TM_from_str "1RB---_1LC0RG_1LF1RD_1RC1RE_0LC0LF_0RG0LE_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF1LD_1LC1LE_0RC0RF_0LG0RE_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1114_23 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1RE0RG_1LF0RD_1RA0LA_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1LE0LG_1RF0LD_1LA0RA_0RF1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1114_24 : ~halts (TM_from_str "1RB---_1LC1RB_1RD1LC_1RE0RD_0LF0LB_0LG1LE_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
