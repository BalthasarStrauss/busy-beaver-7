(* SBC7_12700.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12700) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12700_00 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_1RF0RD_0LE0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12700_01 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_1RF0RD_0LE1LC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12700_02 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_1RF0RD_0LF0RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12700_03 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_1RF1RD_0RC0RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12700_04 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LE0RB_0RF1RF_0LA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12700_05 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RG_0LE---_1RB1RF_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12700_06 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RG_0LE0RB_0RF1RF_0LA---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12700_07 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RG_0LE0RB_1RB1RF_0LA---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_12700_08 : ~halts (TM_from_str "1RB0LB_0RC1LE_0LD0RD_1LE0RF_1LF0LA_1RB1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RE_0RD0LD_1RE0LF_1RF0RA_1LB1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B G [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12700_09 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA---_0LC0RF_0RG0RF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A B G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12700_10 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0LF_0RD0RF_0RC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12700_11 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RE_1RE0RF_0LC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12700_12 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0LA0RD_0RG---_1LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12700_13 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0LC0RD_0RG---_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A B G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12700_14 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0RA0RD_0RG---_1LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
