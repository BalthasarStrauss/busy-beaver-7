(* SBC7_19601.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19601) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19601_00 : ~halts (TM_from_str "1RB1LD_1LC1LA_1RB0LD_0LE0RF_1RA0LB_0LB1RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RA_1LB0RD_0RE0LF_1LA0RB_0RB1LG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19601_01 : ~halts (TM_from_str "1RB1LD_1LC1LA_1RB0LD_0LE0RF_1RC0LB_0LB1RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RA_1LB0RD_0RE0LF_1LC0RB_0RB1LG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19601_02 : ~halts (TM_from_str "1RB1LD_1LC1LA_1RB0LD_0LE0RF_1RC1LE_0LB1RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RA_1LB0RD_0RE0LF_1LC1RE_0RB1LG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=- *)
Lemma sbc7_19601_03 : ~halts (TM_from_str "1RB1LD_1LC1LD_0RD0LB_0LG0RE_0RF---_1LD1RC_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_19601_04 : ~halts (TM_from_str "1RB1LD_1LC1LD_0RE0RB_1LE1RC_0LF0RD_1LA0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RD_0LE0LB_1RE1LC_0RF0LD_1RA0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G D [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19601_05 : ~halts (TM_from_str "1RB1LD_1LC1LE_0LE0RD_1RC1LC_0LF0RA_1LD0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RE_0RE0LD_1LC1RC_0RF0LA_1RD0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19601_06 : ~halts (TM_from_str "1RB1LD_1LC1LE_0LF0LD_0RE---_0RC0LG_1RG1LA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RE_0RF0RD_0LE---_0LC0RG_1LG1RA_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19601_07 : ~halts (TM_from_str "1RB1LD_1LC1LF_1LA0LD_0LE---_0RF0LB_1LA1RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RF_1RA0RD_0RE---_0LF0RB_1RA1LG_1RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19601_08 : ~halts (TM_from_str "1RB1LD_1LC1LF_1LA1RC_1LE0LE_1LF1LD_1LC0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RF_1RA1LC_1RE0RE_1RF1RD_1RC0LG_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19601_09 : ~halts (TM_from_str "1RB1LD_1LC1LF_1RA1LC_1RF0LE_1RF0LB_0RG---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RF_1LA1RC_1LF0RE_1LF0RB_0LG---_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19601_10 : ~halts (TM_from_str "1RB1LD_1LC1LG_1LE0RD_1LF1RC_0LA1RE_1LG---_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RG_1RE0LD_1RF1LC_0RA1LE_1RG---_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E B G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19601_11 : ~halts (TM_from_str "1RB1LD_1LC1RA_1LA0LB_0RC0RE_0RA0RF_1RE0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [1] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19601_12 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LD1LD_0LE0LC_0LF0RF_1RG---_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RD1RD_0RE0RC_0RF0LF_1LG---_0LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_19601_13 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1LA_0RG0LC_1RF0LG_0RA---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RE1RA_0LG0RC_1LF0RG_0LA---_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19601_14 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RD0LB_0LA1RE_0RF0RG_---1LG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
