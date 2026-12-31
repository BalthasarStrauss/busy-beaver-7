(* SBC7_15338.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15338) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15338_00 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LD0RD_0RE0LF_1LB1RA_0RC1LG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15338_01 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LD0RD_0RE0LG_1LF1RA_0LC---_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_15338_02 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RB1LA_0RB1RE_0RG0RF_0LE---_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_15338_03 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RB1LA_0RB1RE_0RG0RF_1RC---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_15338_04 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RB1LA_0RB1RE_0RG0RF_1RC---_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15338_05 : ~halts (TM_from_str "1RB1LB_0LC1RE_0LG1LD_1LA---_0LG1LF_1LC0RG_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LE_0RG1RD_1RA---_0RG1RF_1RC0LG_1LE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D B [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_15338_06 : ~halts (TM_from_str "1RB1LB_0LC1RE_1LA0RD_0LE0RB_0RB1RF_0RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B D [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_15338_07 : ~halts (TM_from_str "1RB1LB_0LC1RE_1LA0RD_1RE0LE_1LF1RG_---0LG_0RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15338_08 : ~halts (TM_from_str "1RB1LB_0LC1RF_0LF1LD_0LE0LC_0RA---_1RG0RE_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LF_0RF1RD_0RE0RC_0LA---_1LG0LE_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15338_09 : ~halts (TM_from_str "1RB1LB_0LC1RF_0LF1LD_0LE0LC_0RA---_1RG0RE_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LF_0RF1RD_0RE0RC_0LA---_1LG0LE_1RC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15338_10 : ~halts (TM_from_str "1RB1LB_0LC1RF_0LF1LD_0LE0RA_0RA---_1RG0RE_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LF_0RF1RD_0RE0LA_0LA---_1LG0LE_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=101 d1a=101 *)
Lemma sbc7_15338_11 : ~halts (TM_from_str "1RB1LB_0LC1RF_1LA0RD_1RE---_0RC0RA_1RC0LG_1LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G C E [0] [0] [0] [0] [1;0;0] [1;0;1] [1;0;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15338_12 : ~halts (TM_from_str "1RB1LB_0LC1RF_1LE1LD_0LC0RB_0RE1RA_0RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15338_13 : ~halts (TM_from_str "1RB1LB_0LC1RF_1LE1LD_0LC0RB_0RE1RA_0RD0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15338_14 : ~halts (TM_from_str "1RB1LB_0LC1RF_1LF0RD_0RE---_1LB1RA_0RE0LG_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
