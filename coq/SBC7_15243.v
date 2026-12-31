(* SBC7_15243.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15243) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15243_00 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1LB_1RE0RE_---1RF_0RG0RD_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15243_01 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1LB_1RE0RE_---1RF_0RG0RD_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15243_02 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1LB_1RE0RE_0LG1RF_0RB0RD_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15243_03 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1LB_1RE0RE_0LG1RF_1RB0RD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15243_04 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1LB_1RE0RE_1LG1RF_1RB0RD_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15243_05 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1LB_1RE0RE_1RG1RF_0RB0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15243_06 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1LB_1RE0RE_1RG1RF_0RB0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15243_07 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1LB_1RE0RE_1RG1RF_1RB0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15243_08 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1LB_1RE0RE_1RG1RF_1RB0RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15243_09 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1LB_1RE0RE_1RG1RF_1RB0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15243_10 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1LB_1RE0RE_1RG1RF_1RB0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15243_11 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1LB_1RE0RE_1RG1RF_1RB0RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15243_12 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1LB_1RE0RG_0LB1RF_0RB0RD_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15243_13 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1LB_1RE0RG_0LB1RF_1RB0RD_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15243_14 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1LB_1RE0RG_1RA1RF_1RB0RD_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
