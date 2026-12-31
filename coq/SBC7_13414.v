(* SBC7_13414.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13414) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13414_00 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LA1RD_1LA1RF_1LC---_0RA0RG_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13414_01 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LA1RD_1LA1RF_1RF---_0RA0RG_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13414_02 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LD0RB_1LA0RA_1RF1LC_0RA0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E G [1] [1] [1;0;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13414_03 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LD0RB_1LA1RA_1RF1LC_0RA0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E G [1] [1] [1;0;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13414_04 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LD1RC_---0LE_0RF1LF_0LG0RA_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13414_05 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LD1RC_---0LE_0RF1LF_0LG0RA_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_13414_06 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LG0LD_1LA0RG_0RF---_0RC0RA_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LE_1RG0RD_1RA0LG_0LF---_0LC0LA_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C A [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_13414_07 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LG0LD_1LA1LA_0RF---_0RC0RA_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LE_1RG0RD_1RA1RA_0LF---_0LC0LA_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C A [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_13414_08 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LG0LD_1LA1LA_0RF---_1RC0RA_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LE_1RG0RD_1RA1RA_0LF---_1LC0LA_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C A [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13414_09 : ~halts (TM_from_str "1RB0LC_0LC1RE_1RB0LD_1LC1RD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=110 d1a=- *)
Lemma sbc7_13414_10 : ~halts (TM_from_str "1RB0LC_0LC1RF_0LG1LD_0LE0LA_1LA0RA_0RC1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LF_0RG1RD_0RE0RA_1RA0LA_0LC1LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B A D [1] [0] [1] [0] [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13414_11 : ~halts (TM_from_str "1RB0LC_0LC1RF_1LA1RD_0LE1RG_1RC0RD_1LC---_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13414_12 : ~halts (TM_from_str "1RB0LC_0LC1RF_1LA1RD_0LE1RG_1RC0RD_1RG---_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=- *)
Lemma sbc7_13414_13 : ~halts (TM_from_str "1RB0LC_0LC1RF_1LC1LD_0LE0LA_1LA0RA_0RC1RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LF_1RC1RD_0RE0RA_1RA0LA_0LC1LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13414_14 : ~halts (TM_from_str "1RB0LC_0LC1RF_1LD1LB_0RE1LD_1LB1RA_0RE0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
