(* BEC7_2236.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2236) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2236_00 : ~halts (TM_from_str "1RB---_1LC0RG_0RC0LD_0LE1LB_1RF1LC_0RF1RG_1RB1RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2236_01 : ~halts (TM_from_str "1RB---_1LC0RG_0RD0LC_1LB1RE_1RA1RF_0RB0LG_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LD0RC_1RB1LE_1LA1LF_0LB0RG_0RE1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2236_02 : ~halts (TM_from_str "1RB---_1LC0RG_0RD0LC_1LB1RE_1RA1RF_0RB0RD_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LD0RC_1RB1LE_1LA1LF_0LB0LD_0RE0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2236_06 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_1LB0LD_1RA1RF_1RC1RG_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LE0RD_1RB0RD_1LA1LF_1LC1LG_0RE0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2236_07 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LB_0RE0LD_0LF1RE_0RB1RF_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RB_0LE0RD_0RF1LE_0LB1LF_0RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2236_08 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LB_0RE0LD_0LF1RE_0RB1RF_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RB_0LE0RD_0RF1LE_0LB1LF_0RF1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2236_14 : ~halts (TM_from_str "1RB---_1LC0RG_1RB0LD_0RE0LC_1RF0RB_0LG1RD_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LB0RD_0LE0RC_1LF0LB_0RG1LD_0RE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2236_15 : ~halts (TM_from_str "1RB---_1LC0RG_1RB0LD_0RE0LC_1RF0RC_0LG1RD_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LB0RD_0LE0RC_1LF0LC_0RG1LD_0RE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2236_16 : ~halts (TM_from_str "1RB---_1LC0RG_1RB0LD_0RE0LC_1RF0RC_1RB1RD_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LB0RD_0LE0RC_1LF0LC_1LB1LD_0RE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2236_17 : ~halts (TM_from_str "1RB---_1LC0RG_1RD0LB_0LE1LD_1RF0LA_1RG0RF_0RC0RF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2236_18 : ~halts (TM_from_str "1RB---_1LC0RG_1RD0LC_0LE0RF_1RA1LB_1RB1RC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LD0RC_0RE0LF_1LA1RB_1LB1LC_0RE0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2236_19 : ~halts (TM_from_str "1RB---_1LC0RG_1RD0LC_0LE0RF_1RF1LB_1RB1RC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LD0RC_0RE0LF_1LF1RB_1LB1LC_0RE0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2236_20 : ~halts (TM_from_str "1RB---_1LC0RG_1RD0LC_1LE1RF_1RA1LB_1LD1RD_0LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LD0RC_1RE1LF_1LA1RB_1RD1LD_0RG1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2236_21 : ~halts (TM_from_str "1RB---_1LC0RG_1RD0LC_1LE1RF_1RA1LB_1RD0LD_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LD0RC_1RE1LF_1LA1RB_1LD0RD_0RE1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2236_22 : ~halts (TM_from_str "1RB---_1LC0RG_1RD0LC_1LE1RF_1RA1LB_1RD1RD_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LD0RC_1RE1LF_1LA1RB_1LD1LD_0RE1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2236_23 : ~halts (TM_from_str "1RB---_1LC0RG_1RD0LC_1LE1RF_1RA1LB_1RD1RD_0LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LD0RC_1RE1LF_1LA1RB_1LD1LD_0RG1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
