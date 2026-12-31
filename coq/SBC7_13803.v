(* SBC7_13803.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13803) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_13803_00 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RG_1LE1LD_1RB0LF_1RA1LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LG_1RE1RD_1LB0RF_1LA1RC_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [1] [1] [0;1;1] [1] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111010 d1=111011 d1a=111 *)
Lemma sbc7_13803_01 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0RC_0LE1RE_1LB1LA_0RB0LG_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [0] [1;0;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] [1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13803_02 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0RE_1LA1RE_1LA1RG_1LD---_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13803_03 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD1LC_1RE0RA_1LF---_1LG0LC_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13803_04 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD1RG_0LA0RE_1LF0RC_0LD---_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_13803_05 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD1RG_1LE0RB_1LA0LA_---0RA_0LE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [0] [1] [0;1;1] [0;1;0] [0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_13803_06 : ~halts (TM_from_str "1RB0LD_1RC1RG_0LA---_0RA1RE_1LE1LF_0LG0RF_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A D [0] [0] [1;1;0] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13803_07 : ~halts (TM_from_str "1RB0LD_1RC1RG_0RD---_1RE1LA_0LF0RB_0LB1LF_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13803_08 : ~halts (TM_from_str "1RB0LD_1RC1RG_0RD0RA_1LE0RG_0LF0RB_1LA1RC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_13803_09 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0LF_0RA1LE_1RC0LF_1RA0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [0] [0;0] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_13803_10 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0LF_0RA1LE_1RE0LF_1RA0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [0] [0;0] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=110010 d1=110011 d1a=11 *)
Lemma sbc7_13803_11 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0LF_1RG0LE_0RA0LD_0LC1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E E A [0] [0] [0;1;0] [0] [1;1;0;0;1;0] [1;1;0;0;1;1] [0;1;0;0;1;0] [1;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13803_12 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RA_0RF0LE_0RB1RE_0LC---_1RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13803_13 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RA_0RF1LE_0RA1RF_0LC0RB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13803_14 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RA_0RF1LE_0RA1RF_0LC0RB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
