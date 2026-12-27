(* BEC7_2055.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2055) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2055_00 : ~halts (TM_from_str "1RB---_0LC0LG_1LD1LB_1RE1LD_0RF0RE_0LA1RE_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_2055_01 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_0LE0RC_1LA1RF_1LG0LF_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2055_02 : ~halts (TM_from_str "1RB---_0LC0RE_1LF0LD_1LE1LB_0RB1RA_1LG0RB_1RB0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2055_03 : ~halts (TM_from_str "1RB---_0LC1LE_1RD1RC_1LE0RD_0LE0LF_1RG1LF_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_1LD1LC_1RE0LD_0RE0RF_1LG1RF_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_2055_04 : ~halts (TM_from_str "1RB---_0LC1RB_1RD0RC_1LE0LF_1LG1LF_0LD0RA_1RC1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_2055_05 : ~halts (TM_from_str "1RB---_0LC1RF_1LE1LD_1LC1LG_0RB0LE_1RB0RF_1RB0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2055_06 : ~halts (TM_from_str "1RB---_0RC0LF_0LC0LD_1RE1LD_1RA0RF_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_0RC0RD_1LE1RD_1LA0LF_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2055_07 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LB_1RE1LD_0LC0RE_1LD0LG_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2055_08 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RC_0LD0LE_1LF1RF_0RG0LE_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1RD0LC_0RD0RE_1RF1LF_0LG0RE_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2055_09 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1RB_1RE---_1LF1RE_0LG0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_1LD1LB_1LE---_1RF1LE_0RG0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2055_10 : ~halts (TM_from_str "1RB---_0RC1LF_0LD0RB_1RE0LB_1RC0LG_1LD0RE_1LE1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat G B C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2055_11 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RD_1LE1RG_1RF0LE_0LB0RA_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LD_1RE1LG_1LF0RE_0RB0LA_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2055_12 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RA_0LF0LE_0RA1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LA_0RF0RE_0LA1LG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2055_13 : ~halts (TM_from_str "1RB---_0RC1RD_1RD0RF_1LE1RC_1LF0LE_0RG0LE_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1LD0LF_1RE1LC_1RF0RE_0LG0RE_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_2055_14 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RD_1LE1RG_0LF0LE_0RA1RC_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0RD0LD_1RE1LG_0RF0RE_0LA1LC_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_2055_15 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RG_1LE0RA_1RA0LF_0LE1RD_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LG_1RE0LA_1LA0RF_0RE1LD_0LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_2055_16 : ~halts (TM_from_str "1RB---_1LB0LC_1LD1LB_1RE1RD_0LF0RD_0LA0LG_0RB1LE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C D (@nil Sym) (@nil Sym) [0;1] [1;1] [0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2055_17 : ~halts (TM_from_str "1RB---_1LC0LF_1RD1LC_0LE0RD_1RC1LB_1RC0LG_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2055_18 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1RC_0RE0LD_1RF1RA_0LF1LG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD1LC_0LE0RD_1LF1LA_0RF1RG_0RC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2055_19 : ~halts (TM_from_str "1RB---_1LC1LF_1LD1RC_1RE0LE_1LA1LE_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2055_20 : ~halts (TM_from_str "1RB---_1LC1RA_0LC1LD_1RE1RF_---1RF_0RA1LG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RC1RD_1LE1LF_---1LF_0LA1RG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_2055_21 : ~halts (TM_from_str "1RB---_1LC1RA_1RB1LD_1RD1RE_0RC0RF_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1LB1RD_1LD1LE_0LC0LF_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2055_22 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1RF0RF_0RG1RF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_1LF0LF_0LG1LF_1LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2055_23 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1RF0RF_1LE1RG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_1LF0LF_1RE1LG_0LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_2055_24 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_0LC0RF_1RD0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_0RC0LF_1LD0LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.
