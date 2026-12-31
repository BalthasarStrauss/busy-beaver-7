(* SBC7_15050.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15050) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15050_00 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RF1RD_1RG1LE_1RE0LB_0RA0LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15050_01 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RF1RD_1RG1LE_1RE0LB_0RA0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_15050_02 : ~halts (TM_from_str "1RB0RF_1LC1RC_1LF0RD_---1LE_0LB0LF_1RG0LE_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_1RF0LD_---1RE_0RB0RF_1LG0RE_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;1;1;1;0;1] [1;0;0;1;0;0] [0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_15050_03 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RE0LD_1LB0LG_0RA1RF_0RA0LE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_15050_04 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RE0LD_1LB0LG_1LE1RF_0RA0LE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_15050_05 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LA0LD_1LE0RF_1LF0LB_1RG1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LD_0RA0RD_1RE0LF_1RF0RB_1LG1RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15050_06 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LD0LD_1RE0LE_0LF0LA_0RG1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15050_07 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LD0RD_1RE0LE_0RB0LA_0RG---_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15050_08 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LD0RD_1RE0LE_0RB0LA_1RG0RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15050_09 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LD0RD_1RE0LE_0RB0LA_1RG0RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15050_10 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LD1RD_1RF0LE_0RA1LC_0RB1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15050_11 : ~halts (TM_from_str "1RB0RF_1LC1RD_0RF0LD_1RE0LE_0RB1RG_0RE0LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15050_12 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LF0LD_1RA0RE_0LB---_0RG0LG_0LG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15050_13 : ~halts (TM_from_str "1RB0RF_1LC1RD_1RA0LD_1RA1LE_0LG0RA_0LE---_1LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1;0] [1] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15050_14 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_0LE0LF_1RF1LG_0RA1LC_0LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.
