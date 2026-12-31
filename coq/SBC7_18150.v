(* SBC7_18150.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18150) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18150_00 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LD1RE_1RB0LE_1RF0LB_0RG---_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18150_01 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LD1RE_1RB0LE_1RF0LB_0RG---_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18150_02 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LD1RE_1RB0LE_1RF0LB_0RG---_0LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18150_03 : ~halts (TM_from_str "1RB0LD_0RC1LF_0RD0RG_0LE---_1LA1LB_1RC1RE_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_18150_04 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LB1RD_0RE0LD_1LF1RA_0LA0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [0] [1] [0;1;0;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18150_05 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RD_1RE0LB_0RF1LF_0LA0RE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18150_06 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RD_1RE0LB_0RG1LF_---0LA_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_18150_07 : ~halts (TM_from_str "1RB0LD_0RC1LG_1RD0LB_0RE0LD_1LF1RA_0LA0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [0] [1] [0;1;0;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18150_08 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RE_0LA1RC_0RA0RF_1RG0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18150_09 : ~halts (TM_from_str "1RB0LD_0RC1RC_1RD---_1LA1RE_1LA0RF_0LB1RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18150_10 : ~halts (TM_from_str "1RB0LD_0RC1RC_1RD0RF_1LA0RE_0LC0LA_0RG1RD_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18150_11 : ~halts (TM_from_str "1RB0LD_0RC1RC_1RD1RG_1LA1RE_0LF0RC_---1RD_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_18150_12 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA---_0LA1RE_1LA1RF_0RA0RG_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E G [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18150_13 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LC1RD_1LA1RD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18150_14 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD---_1LA1RG_1RF1RG_0RA0RE_1LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
