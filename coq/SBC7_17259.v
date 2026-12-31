(* SBC7_17259.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17259) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17259_00 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0RE_1RE1RG_0LE1LF_1LC0LE_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17259_01 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0RF_1LE1RG_1LC0LF_0LF1LE_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17259_02 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1RA_1LE0RA_1LF0LE_1RA1LD_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17259_03 : ~halts (TM_from_str "1RB1RG_0RC0LB_0LD---_0LE1LD_1RF1RC_1RA0RA_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17259_04 : ~halts (TM_from_str "1RB1RG_0RC0LB_0LD0LA_1LE0LC_1RD1LF_1LB0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_0RD0RA_1RE0RC_1LD1RF_1RB0LA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17259_05 : ~halts (TM_from_str "1RB1RG_0RC0LB_0LD0LB_1LE---_1RF1LC_1RA0RF_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17259_06 : ~halts (TM_from_str "1RB1RG_0RC0LB_0LD0LB_1LE---_1RF1LC_1RG0RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A G [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17259_07 : ~halts (TM_from_str "1RB1RG_0RC0LB_0LD0RA_1LE---_1RA0LF_1LC0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17259_08 : ~halts (TM_from_str "1RB1RG_0RC0LB_0LD0RD_1LE1RG_1RA0LF_1LC0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_17259_09 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD0RA_1LE---_0LF0LD_1RG1LC_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD0LA_1RE---_0RF0RD_1LG1RC_0LC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [1;0;0] [1] [1;1;0;1;0;1] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17259_10 : ~halts (TM_from_str "1RB1RG_0RC0LB_1RD0RF_1LE0RB_0LG0LF_1LA---_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17259_11 : ~halts (TM_from_str "1RB1RG_0RC0LC_0RD1RE_1LA0RE_0RF---_1LD1RC_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17259_12 : ~halts (TM_from_str "1RB1RG_0RC0LC_0RD1RE_1LA0RG_0RF---_1LD1RC_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17259_13 : ~halts (TM_from_str "1RB1RG_0RC0LC_0RD1RF_1LE0RF_1LA---_0RA1LE_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17259_14 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LD0RA_1LE1LE_0LF0RB_1RF1RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.
