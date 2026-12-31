(* SBC7_14612.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14612) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14612_00 : ~halts (TM_from_str "1RB0RC_0LA1RE_1LD0RG_0LE---_1RF0LG_0RB1LA_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14612_01 : ~halts (TM_from_str "1RB0RC_0LA1RE_1LD0RG_0LE0RC_1RF0LF_0RB1LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_14612_02 : ~halts (TM_from_str "1RB0RC_0LA1RE_1RD1RD_1LE1RA_1RA0LF_0LG---_1LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14612_03 : ~halts (TM_from_str "1RB0RC_0LA1RF_1RD0LE_1LC1RA_1LF1RE_0RD0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14612_04 : ~halts (TM_from_str "1RB0RC_0LA1RG_1LD---_0LE0RF_1RF1RC_0RB0LC_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14612_05 : ~halts (TM_from_str "1RB0RC_0LA1RG_1RD---_1LE1RA_1RD0LF_1LG1LE_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14612_06 : ~halts (TM_from_str "1RB0RC_0LA1RG_1RD0LE_1LC1RA_1LF1LC_0RD1RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14612_07 : ~halts (TM_from_str "1RB0RC_0LB0LC_0RD1LE_1LE1RF_0LF0RA_1RC0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14612_08 : ~halts (TM_from_str "1RB0RC_0LB0LC_1RD1LF_1RE0LA_1LB0LA_0LD1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB0RC_1LD1RF_1LE0RA_1RB0RA_0RD1RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14612_09 : ~halts (TM_from_str "1RB0RC_0LB0LC_1RD1LF_1RE0LA_1LB0LA_0LD1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB0RC_1LD1RF_1LE0RA_1RB0RA_0RD1RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14612_10 : ~halts (TM_from_str "1RB0RC_0LB0LC_1RD1LF_1RE0LA_1LB0LA_0LD1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB0RC_1LD1RF_1LE0RA_1RB0RA_0RD1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14612_11 : ~halts (TM_from_str "1RB0RC_0LB0RC_0LD1RG_1RE0LE_0RF1LC_1LC1RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14612_12 : ~halts (TM_from_str "1RB0RC_0LB0RC_0RD---_1LE1RF_0LF0RA_1RG0LG_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_14612_13 : ~halts (TM_from_str "1RB0RC_0LB0RC_1LD---_1RD1RE_1LF0RA_0RD0LG_0LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14612_14 : ~halts (TM_from_str "1RB0RC_0LB1LA_1RF1RD_1LE0RA_1LF1LD_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB1RA_1LF1LD_1RE0LA_1RF1RD_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.
