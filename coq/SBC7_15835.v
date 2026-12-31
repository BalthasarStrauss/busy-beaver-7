(* SBC7_15835.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15835) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15835_00 : ~halts (TM_from_str "1RB1LE_0LB1RC_0RD0LD_1LE1RF_0LA0RC_0RE1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15835_01 : ~halts (TM_from_str "1RB1LE_0LB1RC_0RD0LG_1LE1RF_0LA0RC_0RE1RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15835_02 : ~halts (TM_from_str "1RB1LE_0LB1RC_0RD0LG_1LE1RF_0LA0RC_0RE1RC_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_15835_03 : ~halts (TM_from_str "1RB1LE_0LB1RC_0RD0RB_1LE1RF_0LA1LB_1RB0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15835_04 : ~halts (TM_from_str "1RB1LE_0LB1RC_0RD0RG_0LE0LC_1RF0LE_1LA0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15835_05 : ~halts (TM_from_str "1RB1LE_0LB1RC_0RD0RG_1LD0LE_1RF0LE_1LA0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15835_06 : ~halts (TM_from_str "1RB1LE_0LB1RC_0RD0RG_1LE1RF_0LA1LB_1RB0LA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15835_07 : ~halts (TM_from_str "1RB1LE_0LB1RC_0RD1LC_1LB0RE_1LF1RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB1LC_0LD1RC_1RB0LE_1RF1LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_15835_08 : ~halts (TM_from_str "1RB1LE_0LB1RC_0RD1RF_1LE0RF_0LA1LC_0LG0RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15835_09 : ~halts (TM_from_str "1RB1LE_0LB1RC_0RD1RF_1LE1RA_0LA0RF_0RA0LG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15835_10 : ~halts (TM_from_str "1RB1LE_0LB1RC_1LD0RE_0LA1RC_0LF0RD_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB1LC_1RD0LE_0RA1LC_0RF0LD_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_15835_11 : ~halts (TM_from_str "1RB1LE_0LB1RC_1RD---_0LE0RA_0RG1RF_1LG0LD_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15835_12 : ~halts (TM_from_str "1RB1LE_0LC---_0LA1RD_0RE---_0LF1LF_0RG0LC_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_0RA1LD_0LE---_0RF1RF_0LG0RC_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15835_13 : ~halts (TM_from_str "1RB1LE_0LC---_0LA1RD_0RE---_1LF0RC_0LA0LG_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_0RA1LD_0LE---_1RF0LC_0RA0RG_0LG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15835_14 : ~halts (TM_from_str "1RB1LE_0LC---_0LA1RD_0RE0LF_1LC0RC_---0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_0RA1LD_0LE0RF_1RC0LC_---0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
