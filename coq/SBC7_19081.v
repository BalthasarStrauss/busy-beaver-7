(* SBC7_19081.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19081) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19081_00 : ~halts (TM_from_str "1RB0RF_0LC1LG_---0RD_1LE0LB_0LF1LD_1RA1RD_0RG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RG_---0LD_1RE0RB_0RF1RD_1LA1LD_0LG1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B D [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19081_01 : ~halts (TM_from_str "1RB0RF_0LC1LG_---0RD_1LE0LB_0LF1LD_1RA1RD_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RG_---0LD_1RE0RB_0RF1RD_1LA1LD_1LA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B D [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19081_02 : ~halts (TM_from_str "1RB0RF_0LC1LG_1LD1RD_0RE1RF_1LC1RB_---0LB_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RG_1RD1LD_0LE1LF_1RC1LB_---0RB_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19081_03 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RD0LD_0RE0RF_1LB1RC_0LE0RD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19081_04 : ~halts (TM_from_str "1RB0RF_0LC1RA_0LF0RD_1RE---_0RB0LE_0LD1LG_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LA_0RF0LD_1LE---_0LB0RE_0RD1RG_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_19081_05 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LE0LD_1LC1LA_1RC1RA_1RG1RD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_19081_06 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LE0LD_1LC1LA_1RC1RF_1RG1RD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19081_07 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RE0LD_0RE1LB_1LB0RG_0LD1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19081_08 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RE0LD_0RE1LB_1LB0RG_1LB1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19081_09 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LA1LC_0RF1RE_0RD0RG_1LB0LA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=011011 d1a=- *)
Lemma sbc7_19081_10 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LA1LD_0RE0LG_1RA1RF_1RB---_0LC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19081_11 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LE0LD_1RC0RG_1RF0LE_0RB1LA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=011011 d1a=- *)
Lemma sbc7_19081_12 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LF1LD_0RE0LG_1RA1RF_1RB---_0LC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19081_13 : ~halts (TM_from_str "1RB0RF_0LC1RE_0LD1LC_1LA1RG_0LA1RG_0RE0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E B [0] [0] [1;0;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19081_14 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LA0RD_0RB---_1RF0RA_1LG0LE_1RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
