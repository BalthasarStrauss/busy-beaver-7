(* SBC7_14138.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14138) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14138_00 : ~halts (TM_from_str "1RB0LF_0LC1RB_1RE1LD_1LE1RA_0RA1LF_0LC0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LB_1LE1RD_1RE1LA_0LA1RF_0RC0LG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111011 d1=101011 d1a=1 *)
Lemma sbc7_14138_01 : ~halts (TM_from_str "1RB0LF_0LC1RC_---1RD_1RE1LG_1RF1RF_1LD0RA_1LA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;1;0] [1] [1;1;1;0;1;1] [1;0;1;0;1;1] [1;1;0;1;1;0] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14138_02 : ~halts (TM_from_str "1RB0LF_0LC1RC_0LA0RD_1RE1LB_1LA0RD_1LG---_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LC_0RA0LD_1LE1RB_1RA0LD_1RG---_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14138_03 : ~halts (TM_from_str "1RB0LF_0LC1RC_0LA0RD_1RE1LB_1LA1LB_1LG---_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LC_0RA0LD_1LE1RB_1RA1RB_1RG---_1LC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14138_04 : ~halts (TM_from_str "1RB0LF_0LC1RC_1LA0RD_1RE0RG_1LF0RF_0RB1LD_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F D [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14138_05 : ~halts (TM_from_str "1RB0LF_0LC1RC_1LA1RD_1LE0LG_1LG0RB_1LD---_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LC_1RA1LD_1RE0RG_1RG0LB_1RD---_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14138_06 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RE0LD_1LA0RC_1RD1RB_---0LG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14138_07 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RE0LD_1LA0RC_1RD1RB_---0LG_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14138_08 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RE0LD_1LA0RC_1RD1RB_---0LG_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14138_09 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RE0LD_1LA0RC_1RD1RB_---1LG_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14138_10 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RG1RD_0RE0LG_1RF---_1LA1RF_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14138_11 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RG1RD_1RE0LG_0LA---_1LA1RF_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14138_12 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RG1RD_1RE0LG_0LF---_1LA1RF_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14138_13 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RG1RD_1RE0LG_1LA---_1LA1RE_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14138_14 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RG1RD_1RE0LG_1LA---_1LA1RF_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
