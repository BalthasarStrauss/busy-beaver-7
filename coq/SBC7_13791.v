(* SBC7_13791.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13791) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13791_00 : ~halts (TM_from_str "1RB0LD_1RC1RD_0RD0LE_1LE0LG_0LB0RF_0RC1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13791_01 : ~halts (TM_from_str "1RB0LD_1RC1RD_0RD0LG_1LE0LF_0LB0RA_0RA---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13791_02 : ~halts (TM_from_str "1RB0LD_1RC1RD_0RD0RC_1LE1RF_0LB0RA_1RG---_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13791_03 : ~halts (TM_from_str "1RB0LD_1RC1RD_0RD1LF_1LE0LF_0LB0RA_0RA0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13791_04 : ~halts (TM_from_str "1RB0LD_1RC1RD_0RD1LF_1LE0LG_0LB0RC_0RA0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13791_05 : ~halts (TM_from_str "1RB0LD_1RC1RD_0RD1LG_1LE0LF_0LB0RA_0RA---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13791_06 : ~halts (TM_from_str "1RB0LD_1RC1RD_0RD1LG_1LE0LF_0LB0RA_0RA---_0RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_13791_07 : ~halts (TM_from_str "1RB0LD_1RC1RD_0RD1RA_0RE0RF_1LF0RB_1LG---_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C E [0] [1] [1;0] [1] [0;0;1;1;1;1] [1;0;1;1;1;1] [1;0;1;0;1;0] [1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13791_08 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0RD_0RG0LE_0RF1RE_0LC---_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13791_09 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1LG_0RG1RE_0LF---_1RC0LF_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13791_10 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RE_1LE1LA_1LA1RF_---1RG_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13791_11 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RF_0LE1LA_0RC1RB_0RE0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13791_12 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RF_0LE1LA_0RC1RB_0RE0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13791_13 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RF_0LE1LA_0RG1RB_0RE1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13791_14 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RF_0LE1LA_1RA1RB_0RE0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
