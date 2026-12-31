(* SBC7_19068.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19068) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19068_00 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD---_0LB1RE_0LE1LF_1LA0LC_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19068_01 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD---_0LF1LA_1RF1RF_1LG0LB_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19068_02 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD---_0LF1LA_1RF1RF_1LG1RA_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19068_03 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD---_0RD1RE_0LE1LF_1LA0LC_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19068_04 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD---_1LF1LA_1LD1RF_1LG1RA_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19068_05 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LC0LD_0LE1LD_1RF1RG_1RB---_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19068_06 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LC0LD_0LE1LD_1RF1RG_1RE---_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_19068_07 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LD0RF_1RD0LE_1LG0RF_1RA---_0LD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [1] [0;1;0] [1] [0;1;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19068_08 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD0LE_1LC---_0LB1LF_1LA0LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19068_09 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD0LE_1LC---_0RE1LF_1LA0LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19068_10 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD0LE_1LC---_0RF1LF_1LA0LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19068_11 : ~halts (TM_from_str "1RB0RF_0LB0LC_0LD0LE_1RE1LF_0RA---_1LC1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB0RC_0RD0RE_1LE1RF_0LA---_1RC1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19068_12 : ~halts (TM_from_str "1RB0RF_0LB0LC_1LD1RE_0LE0RA_1RF0LF_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19068_13 : ~halts (TM_from_str "1RB0RF_0LB0LC_1LD1RE_0LE0RB_1RF1LD_0RC1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19068_14 : ~halts (TM_from_str "1RB0RF_0LB0RC_1LD1RE_0LE0RA_1RF0LF_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
