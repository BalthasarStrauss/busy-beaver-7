(* SBC7_19067.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19067) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_19067_00 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD1RG_1LE0RD_1LF0RG_1LA---_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B G [1] [1] [1;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_19067_01 : ~halts (TM_from_str "1RB0RE_1RC1RC_0LD---_1RG0LE_1LD0LF_0RG1RE_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19067_02 : ~halts (TM_from_str "1RB0RE_1RC1RC_1LD0LF_1RA1LE_1LC1RF_0LD0LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LC_1RD0RF_1LA1RE_1RC1LF_0RD0RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19067_03 : ~halts (TM_from_str "1RB0RE_1RC1RE_0LD---_1RE1LE_0RF0LE_1LC1RG_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19067_04 : ~halts (TM_from_str "1RB0RE_1RC1RE_1RD0LC_0LB0RG_1LF0RD_---1LC_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A D [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19067_05 : ~halts (TM_from_str "1RB0RE_1RC1RF_0LD---_0LE1LD_1RA1RF_0RG0RA_0LB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19067_06 : ~halts (TM_from_str "1RB0RE_1RC1RF_0LD---_0LE1LD_1RA1RF_0RG0RA_1LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19067_07 : ~halts (TM_from_str "1RB0RE_1RC1RF_0LD---_0LE1LD_1RA1RF_0RG0RA_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19067_08 : ~halts (TM_from_str "1RB0RE_1RC1RF_0LD---_0LE1LD_1RA1RF_0RG0RA_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19067_09 : ~halts (TM_from_str "1RB0RE_1RC1RF_0LD---_0LE1LD_1RA1RF_0RG0RA_1RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19067_10 : ~halts (TM_from_str "1RB0RE_1RC1RF_0LD---_0LE1LD_1RA1RF_1RG0RA_0LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19067_11 : ~halts (TM_from_str "1RB0RE_1RC1RF_0LD---_0LE1LD_1RE1RF_1RG0RA_0LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_19067_12 : ~halts (TM_from_str "1RB0RE_1RC1RF_0LD0LE_1LF1LE_0RA0LC_1RG---_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_19067_13 : ~halts (TM_from_str "1RB0RE_1RC1RF_0LD0LE_1LF1LE_0RA0LC_1RG---_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19067_14 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD0LC_1RE1LC_0LA0RB_---0LG_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.
