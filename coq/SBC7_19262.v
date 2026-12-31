(* SBC7_19262.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19262) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19262_00 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RF0LD_1LE0RB_0RF0LD_0RA0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19262_01 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RF0LD_1LE1RE_0RF0LB_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19262_02 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RG1RD_0LF1LE_0RA0LD_1RC1LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19262_03 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LD_0LE1LD_1RA1RF_1RC0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19262_04 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LD_0LE1LD_1RE1RF_1RC0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19262_05 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE0LD_0RE0LF_1RE0RB_1RA1LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_19262_06 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE0LD_1LB0LG_1RA1LC_0RA0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_19262_07 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE0LD_1LB1LC_1RA1LC_0RA0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_19262_08 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE0LD_1LB1LC_1RA1LC_0RA0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_19262_09 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE0LD_1LB1LC_1RA1RD_0RA0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_19262_10 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE0LD_1LB1LC_1RA1RE_0RA0LD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_19262_11 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE0LD_1LB1RC_1RA1LC_0RA0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_19262_12 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE0LD_1LB1RD_1RA1LC_0RA0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19262_13 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE1RD_---0RB_1RA1LA_1RG1RC_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19262_14 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LF0LD_0LE1LF_1LB1LF_0RA0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RF0RD_0RE1RF_1RB1RF_0LA0RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.
