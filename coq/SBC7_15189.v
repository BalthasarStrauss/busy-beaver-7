(* SBC7_15189.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15189) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15189_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_0RE0RB_0LB0RA_0RE0LF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15189_01 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_0RE0RB_0LB0RA_0RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15189_02 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC0LB_0LA0RF_1RA0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15189_03 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC0LB_0LC0RF_1RA1RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15189_04 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC0LB_0RD0RF_1RA0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15189_05 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC0LB_0RD0RF_1RA1LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15189_06 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC0LD_0RC0RF_1RA1LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15189_07 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC0LD_0RD0RF_1RA1LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15189_08 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC0LD_1LA0RF_1RA0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15189_09 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC0LD_1LF0RF_1RA1RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15189_10 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC0LD_1RA0RF_1RA0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15189_11 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC0LD_1RF0RF_1RA0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15189_12 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC0LF_1LD0RA_0RE1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15189_13 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1RE0LD_1LB0RF_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_15189_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RF0LD_1LE1RA_1RB0LF_1LD0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1LF0RD_1RE1LA_1LB0RF_1RD0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
