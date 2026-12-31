(* SBC7_14128.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14128) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14128_00 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LF1RD_0RE1LD_1LC1RA_1RD1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14128_01 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LF1RD_0RE1LD_1LC1RA_1RG1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14128_02 : ~halts (TM_from_str "1RB0LF_0LC0RG_0RA1RD_1RE0RD_1LA0RB_1LA1LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14128_03 : ~halts (TM_from_str "1RB0LF_0LC0RG_0RD1RC_1LE1RA_0LA---_0RB0LG_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14128_04 : ~halts (TM_from_str "1RB0LF_0LC0RG_0RD1RC_1LE1RA_0LA---_0RD0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14128_05 : ~halts (TM_from_str "1RB0LF_0LC0RG_0RD1RC_1LE1RA_0LA---_0RD0LG_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14128_06 : ~halts (TM_from_str "1RB0LF_0LC0RG_0RD1RC_1LE1RA_0LA0LA_1RD0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14128_07 : ~halts (TM_from_str "1RB0LF_0LC0RG_0RD1RC_1LE1RA_0LA0RF_1RD0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14128_08 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LA1LD_0RE1RE_0RB0LF_0LD1RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14128_09 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LA1LD_0RE1RE_0RB0LF_1LA1RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14128_10 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LA1RD_0LE1RC_0RA0RF_0RB1RE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14128_11 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LA1RD_1RE1LF_1LF0RB_1RA0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LG_1RA1LD_1LE1RF_1RF0LB_1LA0RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C B [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14128_12 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RD0LD_0RE1LF_1LB1RC_0RA0RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14128_13 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RD0LD_0RE1LF_1LB1RC_0RA1LD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14128_14 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RD0LD_0RE1LF_1LB1RC_0RA1LF_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.
