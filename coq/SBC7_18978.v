(* SBC7_18978.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18978) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18978_00 : ~halts (TM_from_str "1RB0RD_1RC0LD_1RD1RG_0RE1LF_1LF1RC_0LC0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18978_01 : ~halts (TM_from_str "1RB0RD_1RC0LE_0LA---_0RE0LF_1LF1RG_0LG0RB_1RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18978_02 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD0RC_0RE0RA_1LF0LD_1LB0LG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18978_03 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD0RG_1LB---_1LB0LF_0RG1RD_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18978_04 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD0RG_1LB---_1LB0LF_0RG1RE_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18978_05 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD1LF_0RE1LG_1LF1RC_0LC0RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18978_06 : ~halts (TM_from_str "1RB0RD_1RC0LF_0RD0RF_1LE1RB_0LB1RA_0RD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18978_07 : ~halts (TM_from_str "1RB0RD_1RC0LF_1RD0LG_1LE---_1RG0LF_1LE1LB_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_18978_08 : ~halts (TM_from_str "1RB0RD_1RC0LG_0RD0RG_1LE0RF_1LF---_1LG0LD_1LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B G [1] [1] [1;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18978_09 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LA---_0RF0LE_1LF0LC_1LG0RG_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RG_1RA---_0LF0RE_1RF0RC_1RG0LG_1RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18978_10 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD0RE_0LB0LA_1RF1RC_0RC0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_18978_11 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD1RF_0LE0LA_0LB---_0RG0RD_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [0] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18978_12 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD0LE_---0LE_1RG0LF_1LE1RF_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18978_13 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LA1RF_1LE1LD_1RA0LC_0RE0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18978_14 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LA1RG_---0LE_1RF0LC_1LF1LE_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.
