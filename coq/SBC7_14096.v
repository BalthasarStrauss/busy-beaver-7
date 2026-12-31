(* SBC7_14096.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14096) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14096_00 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD1RC_1LE0RB_1LF0RD_0LA1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00 d1=01 d1a=011 *)
Lemma sbc7_14096_01 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD1RE_1LE0LF_0LB0LA_1RD0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F G [0] [0] [0] [0] [0;0] [0;1] [0;1] [0;1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_14096_02 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LC1RD_1RF0LA_1LB0LF_0RB1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14096_03 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0LA_0RA1LA_1LA0LD_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_14096_04 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RB_1LG1LA_1LF1LE_0LC1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LB_1RG1RA_1RF1RE_0RC1RA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14096_05 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RB_1LG1LE_1LF1LE_0LC1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LB_1RG1RE_1RF1RE_0RC1RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14096_06 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RF_---0LE_1LA1RC_1RE1RG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14096_07 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RF_---0LE_1LA1RC_1RE1RG_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110010 d1=111111 d1a=- *)
Lemma sbc7_14096_08 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RG_1LA0LA_0LC0RA_---1RA_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LG_1RA0RA_0RC0LA_---1LA_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;1;1] [0] [1;1;0;0;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14096_09 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1LF_0LG1LE_1LC0LA_0LA0RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1RF_0RG1RE_1RC0RA_0RA0LB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B C A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14096_10 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RE_1LB0RA_1LF1RA_0LC0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_14096_11 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RF_0RE0LA_1LD1RC_1RG---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F A [0] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_14096_12 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RF_1RF0LA_0LD1RC_1RG---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B F [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14096_13 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RG_---1RE_1LG1LA_1RC0LC_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14096_14 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD---_0LA1RG_1LA1RE_1RG0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
