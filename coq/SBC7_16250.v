(* SBC7_16250.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16250) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_16250_00 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LD---_1LA0RG_0RF1RD_0RA0LC_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B F [1] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_16250_01 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LD0LC_1LA0RF_1LF0RD_0LD1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_0RD0RC_1RA0LF_1RF0LD_0RD1LC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D F [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16250_02 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LD0LC_1LE---_0LF1LE_1RA0RB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16250_03 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LD0RE_1RE0RG_0RF0LF_1LC1RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16250_04 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LD0RE_1RE1RG_0RF0LE_1LC1RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16250_05 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LD1RD_1RE0RF_0LA1LB_1LE---_0LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16250_06 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LD1RD_1RE0RF_0LA1LB_1LG---_0LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G D [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16250_07 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LD1RF_1LE---_0LA1LB_1RE0RD_0LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G F [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16250_08 : ~halts (TM_from_str "1RB1LE_0RC1RG_0RD0RB_1LE1RA_0LF1RB_0LA0RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16250_09 : ~halts (TM_from_str "1RB1LE_0RC1RG_0RD0RB_1LE1RA_0LF1RF_0LA1LB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16250_10 : ~halts (TM_from_str "1RB1LE_0RC1RG_0RD0RB_1LE1RA_1LF1RF_0LA0LA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16250_11 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LC1RD_0RF0LA_0LA1LB_0LA0RB_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16250_12 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0LF_0LA0RD_0LB1LB_1RC0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0RF_0RA0LD_0RB1RB_1LC0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16250_13 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0LF_0LA0RD_0LB1LG_1RC0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0RF_0RA0LD_0RB1RG_1LC0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16250_14 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0LF_0LA0RG_0LB1LD_0RA0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0RF_0RA0LG_0RB1RD_0LA0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
