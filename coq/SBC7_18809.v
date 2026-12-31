(* SBC7_18809.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18809) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18809_00 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RE_0LE1RA_1RF0LB_0LF1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18809_01 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RF_0LA0LE_0LB---_0RG1RB_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18809_02 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RF_0LE---_0RG0LF_1RE0LB_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [0;0;1] [1] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18809_03 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RF_0LE0RA_0LG0LF_1RA0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18809_04 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RF_0LE0RA_1LG0LF_1RA0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18809_05 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RF_0LE0RA_1RD0LF_1RG0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B G [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_18809_06 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RF_0LE1LA_1RD0LF_1RG0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B G [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18809_07 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RF_0LE1LG_0LF0LF_1RA0LB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_18809_08 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RF_0LE1LG_0LF0LF_1RA0LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18809_09 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RF_0LE1LG_1RD0LF_1RA0LB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_18809_10 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RF_0LE1LG_1RD0LF_1RA0LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18809_11 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RF_0LE1LG_1RD0LF_1RA0LB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_18809_12 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RG_0LE0LG_0LA0LF_1LE---_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RD1LG_0RE0RG_0RA0RF_1RE---_0LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18809_13 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD1RF_0LA0RB_0RF0LC_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18809_14 : ~halts (TM_from_str "1RB0RA_0RC1LF_1LD1RF_0LE0LG_1RB1LC_0RC0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RF_1RD1LF_0RE0RG_1LB1RC_0LC0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
