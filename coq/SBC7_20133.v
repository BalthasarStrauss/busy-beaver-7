(* SBC7_20133.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20133) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20133_00 : ~halts (TM_from_str "1RB1RD_0LC---_1RG0LD_0RE1LF_1LF1RC_0LC0RA_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20133_01 : ~halts (TM_from_str "1RB1RD_0LC---_1RG0LD_0RE1LF_1LF1RC_0LC0RA_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20133_02 : ~halts (TM_from_str "1RB1RD_0LC---_1RG0LD_0RE1LF_1LF1RC_0LC0RG_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_20133_03 : ~halts (TM_from_str "1RB1RD_0LC0LA_0RE0LD_1RC1LB_1RF0RG_1LA1RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G D [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_20133_04 : ~halts (TM_from_str "1RB1RD_0LC0LA_0RE0LD_1RC1LB_1RF0RG_1LA1RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G D [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_20133_05 : ~halts (TM_from_str "1RB1RD_0LC0LA_0RE0LD_1RC1LB_1RF0RG_1LF1RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G D [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_20133_06 : ~halts (TM_from_str "1RB1RD_0LC0LA_0RE0LD_1RC1LB_1RF0RG_1LF1RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G D [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20133_07 : ~halts (TM_from_str "1RB1RD_0LC0LA_0RG1LA_0RE0LD_1RF---_1LB0RC_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_20133_08 : ~halts (TM_from_str "1RB1RD_0LC0LC_---1LD_0RE0LF_1RA1RE_0LC1LG_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E A [1] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_20133_09 : ~halts (TM_from_str "1RB1RD_0LC0LE_1RE1LD_1RE0LB_0RG0LF_---1RA_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=8 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_20133_10 : ~halts (TM_from_str "1RB1RD_0LC0LE_1RF1LD_1RA0LB_---1LF_0RD0RG_0RF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 8%nat D F D [1] [0] [0;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20133_11 : ~halts (TM_from_str "1RB1RD_0LC0LF_1RE1LD_1LB0RB_0RD1RG_0RC0LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RF_1LE1RD_1RB0LB_0LD1LG_0LC0RB_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20133_12 : ~halts (TM_from_str "1RB1RD_0LC0LG_0LD1LB_1RE1RB_0RF---_0RA0RE_0LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20133_13 : ~halts (TM_from_str "1RB1RD_0LC0LG_1RF0LD_0RE1LB_1LB1RC_0RA1LA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20133_14 : ~halts (TM_from_str "1RB1RD_0LC0LG_1RF0LD_0RE1LB_1LB1RC_0RA1LB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C D [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.
