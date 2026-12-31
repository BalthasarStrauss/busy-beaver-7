(* SBC7_13805.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13805) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13805_00 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RD_0RF1LE_0LC1RA_1LD1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13805_01 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RE_1LF1LE_0RC1LF_1LA0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0LE_1RF1RE_0LC1RF_1RA0LA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13805_02 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RE_1LF1LE_0RF1LF_1LA0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0LE_1RF1RE_0LF1RF_1RA0LA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13805_03 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD1LA_1LE0RA_1RG1LF_1LA---_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD1RA_1RE0LA_1LG1RF_1RA---_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13805_04 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD1LA_1LF1LE_0RF1LF_1LA0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD1RA_1RF1RE_0LF1RF_1RA0LA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_13805_05 : ~halts (TM_from_str "1RB0LD_1RC1RG_1RD0RB_0LA1RE_1LA1RF_0RA0RC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E C [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13805_06 : ~halts (TM_from_str "1RB0LD_1RC1RG_1RD0RC_1LE1RF_1RC1LA_0RA0RB_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111011 d1=101011 d1a=1 *)
Lemma sbc7_13805_07 : ~halts (TM_from_str "1RB0LD_1RC1RG_1RD1RD_1LE0RA_1RC1LF_1LA0LA_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [1;1;0] [1] [1;1;1;0;1;1] [1;0;1;0;1;1] [1;1;0;1;1;0] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13805_08 : ~halts (TM_from_str "1RB0LE_0LB0RC_0LD---_1RE0RA_0RF1LG_1LG1RA_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13805_09 : ~halts (TM_from_str "1RB0LE_0LB0RC_0LD1RG_1RE0LE_0RF1LC_1LC1RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13805_10 : ~halts (TM_from_str "1RB0LE_0LB0RC_0LD1RG_1RE0LE_0RF1LC_1LC1RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_13805_11 : ~halts (TM_from_str "1RB0LE_0LB0RC_0RD0LF_1RE1RG_0LF0RF_1LA1RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E E D [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_13805_12 : ~halts (TM_from_str "1RB0LE_0LB0RC_1LD---_1RD1RE_1LF0RA_0RD0LG_0LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13805_13 : ~halts (TM_from_str "1RB0LE_0LB0RC_1LD1RE_0LE1RA_0RF1LD_1LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13805_14 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD---_1LE0RG_1RB1LF_0LD0LA_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD---_1RE0LG_1LB1RF_0RD0RA_1LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
