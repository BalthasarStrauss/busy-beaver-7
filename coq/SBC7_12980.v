(* SBC7_12980.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12980) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=001010 d1=101010 d1a=101 *)
Lemma sbc7_12980_00 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0LC_1LE0LC_0LF0LA_1RA1LD_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_0LD0RC_1RE0RC_0RF0RA_1LA1RD_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12980_01 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1LE_1LC0LF_1LF0LC_1LA0RG_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1LD1RE_1RC0RF_1RF0RC_1RA0LG_0RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D E C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1111 d1=1110 d1a=1 *)
Lemma sbc7_12980_02 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_0RE1RC_1LF0RC_0LC0LG_1LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [0;0] [1] [1;1;1;1] [1;1;1;0] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12980_03 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_0LA1LE_1LG1LF_0RC0LG_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_0RA1RE_1RG1RF_0LC0RG_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12980_04 : ~halts (TM_from_str "1RB---_1RC1RC_0RD0RG_1LE0LD_0LF1LE_1RA1RC_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_12980_05 : ~halts (TM_from_str "1RB---_1RC1RD_0LB0RC_1RE1RA_1LF0RB_1RF0LG_1LB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12980_06 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RB0LE_1LD0LF_0LE0RF_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12980_07 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RB_1LF0LE_1LD0RC_0LG1RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12980_08 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RG_0LF1LB_1LD0LE_1RF0RC_1RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12980_09 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1RA_1RB1LE_0LC1LD_0RG0RB_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12980_10 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1RD_0RE1LB_1LF0RB_1LB0LG_0LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G E C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12980_11 : ~halts (TM_from_str "1RB---_1RC1RF_1RD1LE_1LC0RA_0LD0LC_1RG0RC_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1LD1RE_1RC0LA_0RD0RC_1LG0LC_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12980_12 : ~halts (TM_from_str "1RB---_1RC1RG_0RD0RB_1RE0LF_0LD1RB_1LD1RF_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12980_13 : ~halts (TM_from_str "1RB0LA_0LB0RC_1LD1RF_1LE0RG_1RB1RF_0RD0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12980_14 : ~halts (TM_from_str "1RB0LA_0LB1LC_1RD0RF_1LA0RE_1RC1RF_0RD1LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
