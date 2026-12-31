(* SBC7_19547.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19547) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_19547_00 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD0RC_1LA1LE_0LC0LE_0RG---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LF_0RD0LC_1RA1RE_0RC0RE_0LG---_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [1;1;0] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19547_01 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD0RE_1LA1RD_---0LC_1RF0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19547_02 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD0RE_1LA1RD_---0LC_1RF0RG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19547_03 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD0RE_1LA1RD_---0LC_1RF0RG_0RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19547_04 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD1RE_1LA1RD_---1LF_1RF0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19547_05 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0LC_1LE1RG_0LB0RC_1RA---_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19547_06 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0LE_1LB---_1RA1LE_0RB0RG_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19547_07 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0LE_0LC---_1RA1LE_0RB0LG_0RF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19547_08 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0LE_0LC---_1RA1LE_0RB0RG_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19547_09 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0LE_0LC---_1RA1LE_0RB0RG_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19547_10 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0LE_0LC---_1RA1LE_0RB0RG_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19547_11 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0LE_0LE---_1RA1LE_0RB0RG_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19547_12 : ~halts (TM_from_str "1RB1LC_1RC1RG_0LD1LB_1LA1RE_0RF---_1RD1LA_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G B [1] [1] [0;1;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19547_13 : ~halts (TM_from_str "1RB1LC_1RC1RG_0LD1RE_1LA1RD_---0LF_0RB0LD_1RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19547_14 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD1LB_0RC1RE_---0RF_1RD1LA_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G B [1] [1] [0;1;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1] [0;1;1;1] 15000%N. Qed.
