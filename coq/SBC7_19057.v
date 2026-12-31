(* SBC7_19057.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19057) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19057_00 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD0RE_1LB0LC_0RB0RF_1RE0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19057_01 : ~halts (TM_from_str "1RB0RE_1RC0LC_1RD1LG_0LE0LG_1RD0RF_1LG---_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19057_02 : ~halts (TM_from_str "1RB0RE_1RC0LC_1RD1LG_1LE0LG_1RD0RF_---1LG_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101011 d1=111011 d1a=11 *)
Lemma sbc7_19057_03 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LB---_1RE1LE_1RF0LB_0RG0LF_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G A [0] [0] [1;0;0] [0] [1;0;1;0;1;1] [1;1;1;0;1;1] [1;0;0;1;0;0] [1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=101 d1a=- *)
Lemma sbc7_19057_04 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LB1LE_1RE1LB_1LG0RF_---1RA_1RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E A [1] [0] [1] [0] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19057_05 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LC1LB_1RE1LF_1RA---_0RG1RF_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19057_06 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LD1RB_1RE1LC_0RF1LG_1LC1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_19057_07 : ~halts (TM_from_str "1RB0RE_1RC0LD_0RD1LF_1LD1RE_0RB0LC_0LE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RD_0LD1RF_1RD1LE_0LB0RC_0RE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19057_08 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LF1LC_0RD0RB_1LG0RC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19057_09 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LF1LC_0RD0RB_1LG0RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19057_10 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LF1LC_0RD0RG_1LB0RC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19057_11 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LF1LC_0RD0RG_1LB0RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19057_12 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LF1LC_0RD0RG_1LG0RC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19057_13 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LF1LC_0RD0RG_1LG0RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19057_14 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LF1LC_1LB0RB_0LG0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.
