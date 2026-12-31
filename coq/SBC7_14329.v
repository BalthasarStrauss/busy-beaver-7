(* SBC7_14329.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14329) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14329_00 : ~halts (TM_from_str "1RB0LG_0LC1RD_0RE0RD_1RC1RE_1RF0LC_0LA---_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14329_01 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LA1LC_1LF0RE_0RD---_0RA0RG_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14329_02 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LA1LC_1LF0RE_1LA---_0RA0RG_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14329_03 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LD0RD_0RE0LG_1LF1RA_0LC---_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14329_04 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LD0RD_0RE0RF_1LB1RA_---1LC_0LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14329_05 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LD0RD_0RE0RF_1LF1RA_0RG1LC_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14329_06 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LD0RD_0RE1RF_1LB1RA_---1LA_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14329_07 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LD1LB_1RC1RE_0RB1RF_1LA---_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14329_08 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LE1RD_0RE0RD_1LF1RC_0LA---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14329_09 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LF0RD_0RE---_1LB1RA_0RE0LG_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14329_10 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LF0RD_0RE---_1LB1RA_0RE0LG_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14329_11 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LF0RD_0RE---_1LB1RA_0RE1LF_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14329_12 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LF1LD_0LE0RE_1LB1RG_0RA0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_14329_13 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LF1LD_1RE1LG_1RA0RF_1RE0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LD_1RF1RD_1LE1RG_1LA0LF_1LE0RC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C F [1] [0] [1] [0] [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_14329_14 : ~halts (TM_from_str "1RB0LG_0LC1RD_1RC1RD_0RE---_1LF1RA_0LA1RE_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.
