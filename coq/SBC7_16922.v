(* SBC7_16922.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16922) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16922_00 : ~halts (TM_from_str "1RB1RE_0LC---_1RA0LD_1LC1RD_1RF1RF_0RC0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16922_01 : ~halts (TM_from_str "1RB1RE_0LC---_1RA0LD_1LC1RD_1RF1RF_0RC0RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16922_02 : ~halts (TM_from_str "1RB1RE_0LC---_1RA0LD_1LC1RD_1RF1RG_0RG0RE_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16922_03 : ~halts (TM_from_str "1RB1RE_0LC---_1RA0LD_1LC1RD_1RF1RG_1LC0RE_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16922_04 : ~halts (TM_from_str "1RB1RE_0LC---_1RA0LD_1LC1RF_1RD1RG_1LC0RE_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16922_05 : ~halts (TM_from_str "1RB1RE_0LC---_1RA0LD_1LC1RF_1RF1RG_1LC0RE_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16922_06 : ~halts (TM_from_str "1RB1RE_0LC---_1RD0LC_1LD0LE_1RF0RG_0RA0RA_1LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16922_07 : ~halts (TM_from_str "1RB1RE_0LC---_1RD1LC_1RG0LE_0RG0RF_1LB0RG_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16922_08 : ~halts (TM_from_str "1RB1RE_0LC---_1RE1LD_0LE0RA_0RF0LB_1LB1RG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1LE1RD_0RE0LA_0LF0RB_1RB1LG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110100 d1=110110 d1a=- *)
Lemma sbc7_16922_09 : ~halts (TM_from_str "1RB1RE_0LC---_1RE1LD_1LE0RA_0LF1RG_0RB1LC_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1LE1RD_1RE0LA_0RF1LG_0LB1RC_0LD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [0] [1] [1;1;0] [1] [1;1;0;1;0;0] [1;1;0;1;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110100 d1=110110 d1a=- *)
Lemma sbc7_16922_10 : ~halts (TM_from_str "1RB1RE_0LC---_1RE1LD_1LE0RA_0LF1RG_1LC1LC_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1LE1RD_1RE0LA_0RF1LG_1RC1RC_0LD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [0] [1] [1;1;0] [1] [1;1;0;1;0;0] [1;1;0;1;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110100 d1=110110 d1a=- *)
Lemma sbc7_16922_11 : ~halts (TM_from_str "1RB1RE_0LC---_1RE1LD_1LE0RA_0LF1RG_1RE1LC_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1LE1RD_1RE0LA_0RF1LG_1LE1RC_0LD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [0] [1] [1;1;0] [1] [1;1;0;1;0;0] [1;1;0;1;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16922_12 : ~halts (TM_from_str "1RB1RE_0LC---_1RF0LD_1LE0RC_1LC0LB_0LA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1LF0RD_1RE0LC_1RC0RB_0RA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_16922_13 : ~halts (TM_from_str "1RB1RE_0LC---_1RF1LD_1RA0LE_1LC0RD_0RC0LG_1RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C F [0] [0] [0] [0] [1;0] [1;1] [0;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16922_14 : ~halts (TM_from_str "1RB1RE_0LC---_1RF1RD_0LE1RA_1LG0LF_0RD0RC_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1LF1LD_0RE1LA_1RG0RF_0LD0LC_0RC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
