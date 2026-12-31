(* SBC7_13506.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13506) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13506_00 : ~halts (TM_from_str "1RB0LC_1LA1RF_0RD1RB_0LE0LG_1LA---_1RG1RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13506_01 : ~halts (TM_from_str "1RB0LC_1LA1RF_0RD1RE_0LE0LG_1LA---_1RG1RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13506_02 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD---_0LE1LD_1RA1RF_0RA0RG_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_13506_03 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD0RA_1LE0LF_1LB0RD_0LC1LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD0LA_1RE0RF_1RB0LD_0RC1RG_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_13506_04 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD0RE_0RC1LA_1LF---_1RG1RF_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G B [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_13506_05 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1LE_0LE1LG_0RA---_0RD0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD1RE_0RE1RG_0LA---_0LD0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01011 d1=01111 d1a=011 *)
Lemma sbc7_13506_06 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1RB_0LE0RG_1RD1RF_0RC0RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1] [1] [0;1;0;1;1] [0;1;1;1;1] [1;1;1;0;0] [0;1;1] [0;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01011 d1=01111 d1a=011 *)
Lemma sbc7_13506_07 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1RB_0LE0RG_1RF0RD_0RC0RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1] [1] [0;1;0;1;1] [0;1;1;1;1] [1;1;1;0;0] [0;1;1] [0;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_13506_08 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1RE_0RC1LA_0RA---_1RG1RF_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G B [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_13506_09 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1RE_0RC1LA_0RA---_1RG1RF_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G B [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13506_10 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LC_0RE0LG_0LB1RF_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13506_11 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LC_0RE1LA_0LB1RE_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13506_12 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LC_0RE1LA_0LB1RE_0RG---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13506_13 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LC_0RE1LA_0LB1RF_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_13506_14 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LE_1LD1LE_0RB1LA_1RA0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.
