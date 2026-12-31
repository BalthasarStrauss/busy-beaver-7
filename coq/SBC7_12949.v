(* SBC7_12949.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12949) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=- *)
Lemma sbc7_12949_00 : ~halts (TM_from_str "1RB---_0LC1RF_1RF1LD_1LE0RB_1LF0LE_1RG0LC_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_1LF1RD_1RE0LB_1RF0RE_1LG0RC_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C E [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12949_01 : ~halts (TM_from_str "1RB---_0LC1RG_1LA1RD_1LC0LE_1LD0RF_1LD0RG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_12949_02 : ~halts (TM_from_str "1RB---_0LC1RG_1RF1LD_1LE0LB_0RD0RC_0RA0LE_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_1LF1RD_1RE0RB_0LD0LC_0LA0RE_0RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12949_03 : ~halts (TM_from_str "1RB---_0RC---_1LD1RE_0LE0RF_0RG0LF_1RC0LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12949_04 : ~halts (TM_from_str "1RB---_0RC---_1LD1RE_0LE0RG_0RF1LD_0LA0RB_1RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12949_05 : ~halts (TM_from_str "1RB---_0RC---_1RD1RF_1RE0LF_0LF0LB_0RG1LE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12949_06 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0RF_0LE0LF_1RB1LC_0LE1RG_0LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RA_1RD0LF_0RE0RF_1LB1RC_0RE1LG_0RG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12949_07 : ~halts (TM_from_str "1RB---_0RC0LB_1LD0RG_0LE0RA_1RG1RF_1LF1RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12949_08 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RF_0LE0RG_1RB0LB_0RD0LG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12949_09 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RG_0LE0RB_1RB0RF_1LE0LA_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12949_10 : ~halts (TM_from_str "1RB---_0RC0LC_0LD1LF_0LE0RB_0RF1LA_1RG0LD_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_0RD1RF_0RE0LB_0LF1RA_1LG0RD_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12949_11 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0RG_1LE0LG_1LA1RF_1RG1LF_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12949_12 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RE_0LE0RB_0RG0RF_0LC---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12949_13 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RE_0LE0RB_0RG1RF_1LG---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12949_14 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0LG_1LE1LB_1LF1LE_0RG0LD_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1LD0RG_1RE1RB_1RF1RE_0LG0RD_0LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
