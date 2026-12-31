(* SBC7_13361.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13361) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13361_00 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LE_1RA1RG_1LF0LC_1RD0RC_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13361_01 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LE_1RA1RG_1LF0LF_1RD0RC_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_13361_02 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LE_1RE1RG_1RA0RF_1RG1LB_1RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13361_03 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LF_1LE0LB_1RF0LC_1LE0RG_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD1RF_1RE0RB_1LF0RC_1RE0LG_1LF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13361_04 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LF_1LE0LB_1RF1RG_1LE0RE_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD1RF_1RE0RB_1LF1LG_1RE0LE_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13361_05 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LF_1RE0LC_1RF1RE_0RA1RG_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13361_06 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LF_1RE0LC_1RF1RE_0RA1RG_1LG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13361_07 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LG_0RE1RA_1RF1RE_1LF1RD_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13361_08 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LG_0RE1RA_1RF1RE_1RA1RD_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13361_09 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LG_0RE1RG_1RF1RE_1RA1RD_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_13361_10 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1RC_1RE0LA_0RF1RE_1RG0RF_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13361_11 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1RC_1RE0LA_0RF1RE_1RG1RF_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13361_12 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1RC_1RE0LC_1RG0RF_0LD1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13361_13 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1RC_1RE0LC_1RG1RF_1RG0LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13361_14 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1RG_0LE0RF_1RF1LD_0RC0RB_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
