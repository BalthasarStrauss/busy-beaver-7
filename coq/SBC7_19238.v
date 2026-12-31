(* SBC7_19238.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19238) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19238_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD0LC_1RE1RB_1LD0RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19238_01 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD0LC_1RE1RB_1LD0RF_1RA0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_19238_02 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD0LD_0LE0RA_1LA1LD_1RC0LA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_0RD0RD_0RE0LA_1RA1RD_1LC0RA_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19238_03 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_0LB---_1RE0RB_0RA1LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19238_04 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_0LB0LB_1RE0RB_1RA1LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19238_05 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_0LE0LB_1RE0RB_1RA1LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19238_06 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_0RB0LB_1RA0RB_1RA1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_19238_07 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_0RB0LB_1RD1LD_1RA1LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [0;1] [0] [1;0;0;0] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_19238_08 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_0RB0LB_1RD1LD_1RA1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [0;1] [0] [1;0;0;0] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19238_09 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_0RB0LB_1RE0RB_1RA1LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19238_10 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_0RC---_1LA1RG_1RE0RC_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E F [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19238_11 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_0RC0LB_1RE0RB_1RA1LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19238_12 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_0RD0LB_1LA---_1RA1RA_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19238_13 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_0RD0LB_1RE0RB_1RA1LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19238_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_0RE0LB_1RE0RB_1RA0LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.
