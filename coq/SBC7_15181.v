(* SBC7_15181.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15181) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15181_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_0LE---_0LF0RD_0RB0LG_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G E [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15181_01 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_0LE0LG_0RF1LC_0LB---_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15181_02 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_0LE1RB_0RF1LC_0LB---_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15181_03 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_0LE1RD_0RF1RE_0LB0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15181_04 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_0LE1RD_0RF1RE_0LB0LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15181_05 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_0LE1RE_0RF1RB_0LB0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15181_06 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_0LE1RE_0RF1RE_0LB0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15181_07 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_0LE1RE_0RF1RE_0LB0LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15181_08 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_0LE1RE_0RF1RE_1LE0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_15181_09 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_1LA0LB_1RF---_0RC0RC_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E C [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15181_10 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_1LE1RE_0RF1RC_1LE0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15181_11 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA1LD_0RB0LE_0RG1RF_0LD---_1LF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15181_12 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA1LD_0RE1RB_0RF0LE_0LB0RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15181_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA1LD_0RE1RB_0RF0LE_0LB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15181_14 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA1RD_0RB0LE_0RG1RF_0LD---_1LF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
