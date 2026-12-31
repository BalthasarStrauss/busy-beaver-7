(* SBC7_13925.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13925) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13925_00 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LA_1LE---_1LA1LG_1RB1LD_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_0LD0RA_1RE---_1RA1RG_1LB1RD_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13925_01 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LC_0LE0RF_1LA0LG_1RE---_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13925_02 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LC_0LE0RF_1LA1RB_0RG---_1LD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13925_03 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LC_0LE0RF_1LA1RB_1RG---_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13925_04 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LC_0LE0RF_1LA1RB_1RG---_1LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13925_05 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LC_0LE0RF_1LA1RB_1RG---_1LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13925_06 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LE_0LE0RF_1LA1RB_0RG---_1LD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13925_07 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LE_0LE0RF_1LA1RB_1RG---_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13925_08 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LE_0LE0RF_1LA1RB_1RG---_1LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13925_09 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LE_0LE0RF_1LA1RB_1RG---_1LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13925_10 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LE_0LE0RF_1LA1RB_1RG---_1LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13925_11 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LE_1LB0RF_1LA0LG_1RE---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13925_12 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LE_1LB0RF_1LA1RB_0RG---_1LD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13925_13 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LE_1LB0RF_1LA1RB_1RG---_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13925_14 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LE_1LB0RF_1LA1RB_1RG---_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
