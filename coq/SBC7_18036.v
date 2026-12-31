(* SBC7_18036.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18036) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18036_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0LB_1LA0RB_0LD1LA_0RG---_0LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [0] [0] [1;0] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18036_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0LG_1LA0RB_0LD1RD_1RC0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18036_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RG_1LA0RB_0LD1RG_1RC0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18036_03 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1LE_0LC---_1LA0LG_0RG0LG_0RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18036_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1RG_0LA---_1LA1RE_1RG0RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18036_05 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1RG_1LA0RB_0LD1RD_1RC0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_18036_06 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_0LA0LF_1RC0LB_0RD1RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_18036_07 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RG_1LA1RF_1LF1RF_0RB0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D C [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_18036_08 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RE_0LA---_0RF0LG_1LD1RA_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_18036_09 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RG_0LA---_0RF0LG_1LD1RA_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18036_10 : ~halts (TM_from_str "1RB0LE_1LB0LC_0RD0LA_1LE0RE_0LF0LG_1RC1LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0RC_0LD0RA_1RE0LE_0RF0RG_1LC1RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18036_11 : ~halts (TM_from_str "1RB0LE_1LB0RC_1RF1LD_1LE0RE_0LC0LG_0RD0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_1LF1RD_1RE0LE_0RC0RG_0LD0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18036_12 : ~halts (TM_from_str "1RB0LE_1LB1LC_0RD0LA_1LE0RE_0LG0LF_0RG---_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB1RC_0LD0RA_1RE0LE_0RG0RF_0LG---_1LC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18036_13 : ~halts (TM_from_str "1RB0LE_1LC---_0LD0RC_1RE1RF_1RC0LG_1LE0LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_0RD0LC_1LE1LF_1LC0RG_1RE0RA_1RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18036_14 : ~halts (TM_from_str "1RB0LE_1LC---_0LE1LD_0RA0RF_1LF1RD_1RG1LC_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E G [1] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.
