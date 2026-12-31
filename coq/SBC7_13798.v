(* SBC7_13798.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13798) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13798_00 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RE_1LA0LD_1LF---_1RA0RG_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13798_01 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RF_---0LC_1LB0RE_1LA0RG_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [0;1] [0] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13798_02 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RF_---0LC_1LB0RE_1LA0RG_1LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [0;1] [0] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13798_03 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RF_1LA1RC_1LD---_0RA0RG_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13798_04 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RF_1LA1RC_1LD---_0RA0RG_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13798_05 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RF_1LA1RC_1RF---_0RA0RG_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13798_06 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RF_1LA1RD_1RF---_0RA0RG_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13798_07 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RG_---0LC_0RF1RB_1LB0RF_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [0;1] [0] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13798_08 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LC0RD_1LA1RD_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13798_09 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD---_1LA1RD_1LB1RF_0RA0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13798_10 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD---_1LA1RD_1LB1RF_0RA0RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13798_11 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD---_1LA1RD_1RF1RF_0RA0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13798_12 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD---_1LA1RD_1RF1RF_0RA0RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13798_13 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD0RB_1LE1LD_0LF1LA_1LG0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD0LB_1RE1RD_0RF1RA_1RG0LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13798_14 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD0RB_1LE1LD_0LF1LA_1LG0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD0LB_1RE1RD_0RF1RA_1RG0LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
