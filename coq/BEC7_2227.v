(* BEC7_2227.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2227) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2227_00 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RC_1LE1RA_0RE0LF_1RA0LG_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RD0LC_1RE1LA_0LE0RF_1LA0RG_0RE1RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B F [1] [0] [0;0;0] [1;1;0] [1;0;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2227_01 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RE_1LE1RA_0LG0LF_0RB0LE_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RD0LE_1RE1LA_0RG0RF_0LB0RE_0LA0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B F [1] [0] [0;0;0] [1;1;0] [1;0;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2227_05 : ~halts (TM_from_str "1RB---_0RC0RE_0LC1LD_0RB1LG_0LF1LD_1RA0LF_1LE---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2227_06 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LA_1RE0LD_1LF0RG_1LD1RB_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RA_1LE0RD_1RF0LG_1RD1LB_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2227_07 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0RD_0LE1RA_0LG1LF_0RB1LE_1RA0RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2227_08 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0RD_0LE1RA_0LG1LF_0RB1LE_1RC0LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2227_09 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LD_1RB0LF_1LC0RG_0RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RD_1LB0RF_1RC0LG_0LC0RF_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2227_10 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RB_0LD1RE_1LF0LA_1RC1LG_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LB_0RD1LE_1RF0RA_1LC1RG_1RE1RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2227_11 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RB_0LD1RE_1LF0LA_1RC1RG_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LB_0RD1LE_1RF0RA_1LC1LG_1RE1RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2227_15 : ~halts (TM_from_str "1RB---_0RC0RF_0LD0LA_0RE0LD_1LA1LF_1LD0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_0RD0RA_0LE0RD_1RA1RF_1RD0LG_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2227_16 : ~halts (TM_from_str "1RB---_0RC0RF_0LD0LA_0RE0LD_1LD1LA_1LE0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_0RD0RA_0LE0RD_1RD1RA_1RE0LG_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2227_17 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1RG_0RE0LD_1LD1LA_1LE0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_0RD1LG_0LE0RD_1RD1RA_1RE0LG_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2227_18 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LA_0RE0LD_1LA0LD_1LC0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RA_0LE0RD_1RA0RD_1RC0LG_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2227_19 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LA_0RE0LD_1LA1LA_1LC0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RA_0LE0RD_1RA1RA_1RC0LG_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2227_20 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LA_0RE0LD_1LD1LA_1LC0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RA_0LE0RD_1RD1RA_1RC0LG_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2227_21 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LA_0RE0LD_1LD1LA_1LE0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RA_0LE0RD_1RD1RA_1RE0LG_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2227_22 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LC_0RE0LG_0RC1LA_1RG1RA_1LC0RD") c0.
Proof. solve_becpos7_vm 5000%N 2%nat D F [1] [0] [1;1;0] [1;0;0] [1;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2227_24 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RG_0RE0LD_0LB1LA_1LC0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LG_0LE0RD_0RB1RA_1RC0LG_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
