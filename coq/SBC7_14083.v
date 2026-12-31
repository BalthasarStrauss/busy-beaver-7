(* SBC7_14083.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14083) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14083_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD---_1LA0LF_1LF1LF_1LA0LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD---_1RA0RF_1RF1RF_1RA0RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14083_01 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD---_1LA0LF_1RG1LD_0LA0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD---_1RA0RF_1LG1RD_0RA0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14083_02 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD---_1LA0RF_0LA1RD_1LA0RE_1LG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14083_03 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD---_1LA0RF_0LA1RD_1LA0RE_1RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14083_04 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD---_1LA0RF_0LA1RD_1LA0RE_1RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14083_05 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD---_1LA1RF_0LA1RD_0RA0LB_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14083_06 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0LE_1LA---_1RG0RF_0LD1LG_1LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14083_07 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0LF_1LA0RF_0RD0LC_0RG---_0LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14083_08 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0LG_1RE1RG_0LA1RF_1LA---_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14083_09 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RA_1LA0RF_0LA1RD_1LB0RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=110101 d1=111101 d1a=111 *)
Lemma sbc7_14083_10 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RB_0LA1RE_0RB1LF_0LD0RB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E E B [0] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14083_11 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RB_0LE1RF_0LA0RF_1LD0RC_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14083_12 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RB_1LA1RF_0LA1RD_0RC0LD_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14083_13 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RB_1LA1RF_0LA1RD_1LD0RC_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10010 d1=00010 d1a=- *)
Lemma sbc7_14083_14 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LA_0LC0RG_0LC0LF_1LD0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1RA_0RC0LG_0RC0RF_1RD0LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [0] [0] [1;0;0;1;0] [0;0;0;1;0] [0;1;1;1;0] (@nil Sym) [1;0;0;1;0] 15000%N. Qed.
