(* SBC7_20295.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20295) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20295_00 : ~halts (TM_from_str "1RB1RF_0RC0LE_1RD1RB_1LE1RA_1LC1LE_0LC0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20295_01 : ~halts (TM_from_str "1RB1RF_0RC0LE_1RD1RB_1LE1RA_1LC1LE_0RC0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20295_02 : ~halts (TM_from_str "1RB1RF_0RC0LE_1RD1RB_1RE1RA_1LC1LE_0LC0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20295_03 : ~halts (TM_from_str "1RB1RF_0RC0LE_1RD1RB_1RE1RA_1LC1LE_0RC0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20295_04 : ~halts (TM_from_str "1RB1RF_0RC0LF_0LD1RA_1LD0LE_1RB0LA_1RD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20295_05 : ~halts (TM_from_str "1RB1RF_0RC0LF_0RD0LE_1RE0RG_0LA1LA_1LB1RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_20295_06 : ~halts (TM_from_str "1RB1RF_0RC0LF_0RD0LE_1RE0RG_0LA1RB_1LB1RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E D [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20295_07 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD1RA_0LE---_1RB1LF_0LE0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20295_08 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD1RA_0LE0RB_1RB1LD_1LD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20295_09 : ~halts (TM_from_str "1RB1RF_0RC0LG_0LD0RB_1RE0LA_0RF1LC_1LC1RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20295_10 : ~halts (TM_from_str "1RB1RF_0RC0LG_1RD1LE_0RE0LB_1LF0RF_0LC0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RG_1LD1RE_0LE0RB_1RF0LF_0RC0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20295_11 : ~halts (TM_from_str "1RB1RF_0RC0LG_1RD1LE_0RE1LA_1LF0RF_0LC0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RG_1LD1RE_0LE1RA_1RF0LF_0RC0RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20295_12 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LD_1LC1LE_0LF1LE_1RG0RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20295_13 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LD_1LC1LE_1LF1LE_1RG0RB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_20295_14 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LD_1LE0RB_1LC0LD_0LF0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
