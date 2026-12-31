(* SBC7_19103.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19103) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19103_00 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RF0RD_0RF1LE_0LB---_0LA0RG_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19103_01 : ~halts (TM_from_str "1RB0RF_1LC0LC_1LE1RD_1RF1LE_0LD0RB_0RC1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19103_02 : ~halts (TM_from_str "1RB0RF_1LC0LD_---0LD_1RE0LG_0LA1RF_1RA0RB_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19103_03 : ~halts (TM_from_str "1RB0RF_1LC0LD_---0RD_0LE1LD_1RE1RA_1RG0RG_1LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19103_04 : ~halts (TM_from_str "1RB0RF_1LC0LD_---1RB_0LE1LD_1RE1RA_1RG0RG_1LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19103_05 : ~halts (TM_from_str "1RB0RF_1LC0LD_0LE0RB_1LC1RE_1RF1LC_0RD1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19103_06 : ~halts (TM_from_str "1RB0RF_1LC0LD_0RA0LC_1RA0LE_1LD1RG_1RG---_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19103_07 : ~halts (TM_from_str "1RB0RF_1LC0LD_1LE1RD_1RF1LE_0LD1RB_0RC1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19103_08 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA1LD_1LE0RC_1LA1LG_1RB1LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA1RD_1RE0LC_1RA1RG_1LB1RF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19103_09 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA1LD_1LE0RC_1LA1LG_1RB1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA1RD_1RE0LC_1RA1RG_1LB1LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19103_10 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RD0LB_0LA0RE_1RF0LD_0RD0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19103_11 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RD0LB_0LA0RE_1RF0LD_0RD1LG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19103_12 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RD0LB_0LA0RE_1RF0LD_0RD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19103_13 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RD0LB_0LA0RE_1RF0LG_0RD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19103_14 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RD0LB_0LA0RE_1RF1RG_0RD1RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
