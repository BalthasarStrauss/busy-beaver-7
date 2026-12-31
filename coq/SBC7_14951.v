(* SBC7_14951.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14951) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14951_00 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1RG_1LF0LA_0LC---_0RG0LG_0LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14951_01 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1RG_1LF0LA_0LC1RA_0RE0LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14951_02 : ~halts (TM_from_str "1RB0RE_1RC0RF_1RD0LF_1LE0RG_0RD0LC_1LC0LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G E [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14951_03 : ~halts (TM_from_str "1RB0RE_1RC0RF_1RD0LF_1LE0RG_0RD0LF_1LC0LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G E [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14951_04 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LC1LD_1RF0LE_0LB0RD_---0RA_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_0RC1RD_1LF0RE_0RB0LD_---0LA_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14951_05 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LD---_1RA1LD_1RB1LF_0LD0RA_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14951_06 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LD---_1RA1LD_1RB1LF_0LD0RE_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14951_07 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LD0LE_0LF1LA_0RB1LD_1RC0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14951_08 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LD0LE_0LF1LA_0RB1LD_1RC0LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14951_09 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LD0RD_1LA1RD_---1LF_0LC1RA_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14951_10 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LD0RD_1LA1RE_1LF0LB_---0LC_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14951_11 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LD0RE_1LA1RD_1LA1LF_0LC---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14951_12 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LD0RE_1RA1LD_0RF1LC_---1LA_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14951_13 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LD0RE_1RA1LD_1RF1LC_---0RG_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14951_14 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LD1LF_1RA1LD_0LF1LC_0RA---_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
