(* SBC7_13603.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13603) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13603_00 : ~halts (TM_from_str "1RB0LD_0LC---_1RE0LD_1LC1RD_1RG1RF_1RG0LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13603_01 : ~halts (TM_from_str "1RB0LD_0LC---_1RF0LD_1LE1LC_0RF1RA_1RG0RB_1LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13603_02 : ~halts (TM_from_str "1RB0LD_0LC---_1RF0LD_1LE1LC_0RF1RA_1RG0RB_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13603_03 : ~halts (TM_from_str "1RB0LD_0LC---_1RF0LD_1LE1LC_0RF1RA_1RG1RF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13603_04 : ~halts (TM_from_str "1RB0LD_0LC---_1RF0LD_1LE1LC_0RF1RC_1RG0RB_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13603_05 : ~halts (TM_from_str "1RB0LD_0LC---_1RF0LD_1LE1LC_0RF1RC_1RG1RF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13603_06 : ~halts (TM_from_str "1RB0LD_0LC---_1RF0LD_1LE1LF_1RA0RC_1RE0RG_0RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13603_07 : ~halts (TM_from_str "1RB0LD_0LC---_1RF1LD_1LE0RG_0LC0LF_0RD1LA_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC---_1LF1RD_1RE0LG_0RC0RF_0LD1RA_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13603_08 : ~halts (TM_from_str "1RB0LD_0LC---_1RF1LD_1LE0RG_0LC1LB_0RD1LA_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC---_1LF1RD_1RE0LG_0RC1RB_0LD1RA_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13603_09 : ~halts (TM_from_str "1RB0LD_0LC---_1RF1RD_0RE0LD_1LF1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13603_10 : ~halts (TM_from_str "1RB0LD_0LC---_1RF1RD_0RE0RB_1LF1RG_0LA0RD_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13603_11 : ~halts (TM_from_str "1RB0LD_0LC---_1RF1RD_0RE0RB_1LF1RG_0LA0RD_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13603_12 : ~halts (TM_from_str "1RB0LD_0LC---_1RF1RD_0RE1LF_1LF1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13603_13 : ~halts (TM_from_str "1RB0LD_0LC---_1RF1RD_0RE1RF_1LF1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13603_14 : ~halts (TM_from_str "1RB0LD_0LC---_1RG1RD_1LE0LG_0LF1LE_1RF1RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
