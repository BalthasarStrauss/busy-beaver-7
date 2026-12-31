(* SBC7_19185.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19185) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_19185_00 : ~halts (TM_from_str "1RB0RG_0LC1LD_1RF1LA_1RA1LE_0LC0LB_0RA1LB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RD_1LF1RA_1LA1RE_0RC0RB_0LA1RB_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_19185_01 : ~halts (TM_from_str "1RB0RG_0LC1LE_0LD1LB_1RA0LA_0RF0RE_1LD0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RE_0RD1RB_1LA0RA_0LF0LE_1RD0RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19185_02 : ~halts (TM_from_str "1RB0RG_0LC1LE_1RG0LD_1RE1LF_1LF1RC_0RA0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19185_03 : ~halts (TM_from_str "1RB0RG_0LC1LF_1LD1LB_0RE0RF_0LA1RA_0RE1RD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19185_04 : ~halts (TM_from_str "1RB0RG_0LC1LF_1LD1LB_0RE0RF_0LG1RA_0RE1RD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19185_05 : ~halts (TM_from_str "1RB0RG_0LC1LF_1RD0LD_0RE0RF_1LB1RC_0LE1RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19185_06 : ~halts (TM_from_str "1RB0RG_0LC1LG_1RA0LD_0LE1RF_0RC1LB_1LE---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RG_1LA0RD_0RE1LF_0LC1RB_1RE---_1RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19185_07 : ~halts (TM_from_str "1RB0RG_0LC1LG_1RA1LD_0RE1LB_1RA0LF_0LD---_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RG_1LA1RD_0LE1RB_1LA0RF_0RD---_1RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19185_08 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RF0LD_0RE1LB_1LB1RC_0LF1RD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_19185_09 : ~halts (TM_from_str "1RB0RG_0LC1RB_0LF0RD_1RE0LC_0LF0RA_1LD1LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LB_0RF0LD_1LE0RC_0RF0LA_1RD1RF_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [1;0] [0] [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19185_10 : ~halts (TM_from_str "1RB0RG_0LC1RB_1RG0LD_1RE1LF_1LF1RC_0RA0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_19185_11 : ~halts (TM_from_str "1RB0RG_0LC1RC_1LF0RD_0RE0RA_1RC0LD_1LA0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_19185_12 : ~halts (TM_from_str "1RB0RG_0LC1RC_1LF0RD_0RE0RA_1RC0LD_1LA0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_19185_13 : ~halts (TM_from_str "1RB0RG_0LC1RC_1LF0RD_0RE0RA_1RC0LG_1LA0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_19185_14 : ~halts (TM_from_str "1RB0RG_0LC1RC_1LF0RD_0RE0RA_1RC1RC_1LA0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.
