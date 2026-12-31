(* SBC7_15026.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15026) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15026_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LC1RB_---1RA_0LA1RG_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15026_01 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LC1RB_---1RA_0LA1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15026_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LC1RB_---1RA_0LA1RG_0RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15026_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LC1RB_---1RA_0LA1RG_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15026_04 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LC1RB_---1RA_1LG1RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15026_05 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LC1RB_---1RA_1LG1RG_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15026_06 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LC1RD_---1RA_0LA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15026_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LC1RD_---1RA_0LA1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15026_08 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LC1RD_---1RA_0LA1RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15026_09 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LC1RD_---1RA_1LG1RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15026_10 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LC1RF_---1LD_0LA0RG_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15026_11 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LC1RF_---1RA_0LA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15026_12 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LC1RF_---1RA_0LA1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15026_13 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LC1RF_---1RA_0LA1RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15026_14 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LE---_1LB1LF_0LG1LA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LE0RD_1RE---_1RB1RF_0RG1RA_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
