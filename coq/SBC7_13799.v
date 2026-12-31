(* SBC7_13799.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13799) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13799_00 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD0RF_1LA0LD_0LF---_1RG0RB_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_13799_01 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD1RA_1RD1LE_0LG0LF_1LA1LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD1LA_1LD1RE_0RG0RF_1RA1RD_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13799_02 : ~halts (TM_from_str "1RB0LD_1RC1RE_1RD---_1LA1RD_1LB1RF_0RA0RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13799_03 : ~halts (TM_from_str "1RB0LD_1RC1RE_1RD---_1LA1RD_1RF1RF_0RA0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13799_04 : ~halts (TM_from_str "1RB0LD_1RC1RE_1RD---_1LA1RD_1RF1RF_0RA0RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13799_05 : ~halts (TM_from_str "1RB0LD_1RC1RE_1RD0LG_1LB0RG_1RF1LE_---0LA_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13799_06 : ~halts (TM_from_str "1RB0LD_1RC1RE_1RD0RF_0LA1RE_1LA1RF_0RA0LG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E B [0] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13799_07 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LA---_1LA1LE_0RA1RG_1RE1RF_1LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13799_08 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LA---_1LA1RE_1LA0RF_1RE1RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13799_09 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD---_1LA1RE_1LA0RF_1RD1RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_13799_10 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD0RB_0RE1RD_0LF0RA_1LG---_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_13799_11 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD0RC_1RA1LE_1LF1LA_1LB1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_0RD0LC_1LA1RE_1RF1RA_1RB1RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13799_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD1RE_0LA1LD_---1RB_1RG0RG_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13799_13 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD1RF_1LE1RD_0RD0LA_1RG---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13799_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_0RD---_1LE1LA_0LB1LE_0RA0RG_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
