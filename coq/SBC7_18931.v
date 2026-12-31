(* SBC7_18931.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18931) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18931_00 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD1LG_1LE1RB_1RF0LB_0RD1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18931_01 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD1LG_1LE1RB_1RF0LB_1RD1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18931_02 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD1LG_1LE1RF_0LF1RB_1RC1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18931_03 : ~halts (TM_from_str "1RB0RC_1RC0LF_1LA1RD_1RE0RA_0LB1RG_0LA1LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_18931_04 : ~halts (TM_from_str "1RB0RC_1RC0LF_1LD1RG_1LB1LE_1RC1RB_---1LC_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [1] [1;1;0] [1] [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18931_05 : ~halts (TM_from_str "1RB0RC_1RC0LF_1RD1LG_1LE0LG_0LB0LB_0RD1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18931_06 : ~halts (TM_from_str "1RB0RC_1RC0LF_1RD1LG_1LE0LG_0LB0LB_1RD1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18931_07 : ~halts (TM_from_str "1RB0RC_1RC0LF_1RD1LG_1LE0LG_0LB0RB_0RD1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18931_08 : ~halts (TM_from_str "1RB0RC_1RC0LF_1RD1LG_1LE0LG_0LB0RF_0RD1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18931_09 : ~halts (TM_from_str "1RB0RC_1RC0LF_1RD1LG_1LE0LG_0LB0RF_1RD1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_18931_10 : ~halts (TM_from_str "1RB0RC_1RC0LF_1RD1RG_0LE---_0RC1LB_1LE0LD_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C A [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18931_11 : ~halts (TM_from_str "1RB0RC_1RC0RA_0RD1LE_1LB1RF_---0LF_1RG0LG_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18931_12 : ~halts (TM_from_str "1RB0RC_1RC0RA_1LD1RD_1RE0RA_1RG0LF_1LE1RF_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18931_13 : ~halts (TM_from_str "1RB0RC_1RC0RD_0RD0LF_1LE0RE_1LA1RC_1LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LD_0LD0RF_1RE0LE_1RA1LC_1RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18931_14 : ~halts (TM_from_str "1RB0RC_1RC0RG_0RD0RB_1RE0LE_1LF0RC_1LD0LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C B [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
