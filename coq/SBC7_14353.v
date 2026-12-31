(* SBC7_14353.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14353) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14353_00 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0LC_0LE0RF_1LA0LG_1RE---_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14353_01 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0LC_0LE0RF_1LA0LG_1RE---_1LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14353_02 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0LC_0LE0RF_1LA0RC_1RE---_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14353_03 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0LC_0LE0RF_1LA0RC_1RE---_1LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14353_04 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0LE_0LE0RF_1LA0LG_1RE---_1LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14353_05 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0LE_0LE0RF_1LA0RC_1RE---_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14353_06 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0LE_1LB0RF_1LA0LG_1RE---_1LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14353_07 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0LF_1LD1RE_---1LF_1RB0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_0LD0RF_1RD1LE_---1RF_1LB0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14353_08 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0LF_1LE---_1LD0LA_1RB0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_0LD0RF_1RE---_1RD0RA_1LB0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14353_09 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0LF_1LE---_1LE0LA_1RB0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_0LD0RF_1RE---_1RE0RA_1LB0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14353_10 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0LG_0LE0RF_1LA0LG_1RE---_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14353_11 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0LG_0LE0RF_1LA0LG_1RE---_1LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14353_12 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0LG_0LE0RF_1LA0RC_1RE---_1LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14353_13 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0RC_1LE1LA_0LF---_0LA0RE_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14353_14 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0RC_1LE1LA_0LF---_0LA0RE_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
