(* SBC7_19154.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19154) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19154_00 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LG_1RA0LE_1LC1LC_1RA0RF_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RG_1LA0RE_1RC1RC_1LA0LF_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19154_01 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LG_1RA0LE_1LC1LC_1RA0RF_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RG_1LA0RE_1RC1RC_1LA0LF_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19154_02 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RG_1LE0LD_0LF0LF_1RB0LA_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LG_1RE0RD_0RF0RF_1LB0RA_0LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D F [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19154_03 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RG_1LE0LD_0LF0LF_1RB0LA_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD1LG_1RE0RD_0RF0RF_1LB0RA_1LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D F [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19154_04 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0LG_0RE1LA_1LF1RC_0LC0RD_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19154_05 : ~halts (TM_from_str "1RB0RF_1RC---_1RD1RE_0LE1RA_1RG1LD_0LD0RG_0RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19154_06 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD0LF_1LE1RA_0LB1RB_0LD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19154_07 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD0LG_1LE1RA_0LB1RB_0LD---_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19154_08 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD1LA_1LE1RA_0LB1RB_0LD0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19154_09 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD1LA_1LE1RA_0LB1RB_0LD0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19154_10 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD1LE_1LE1RA_0LB0RG_0LG---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19154_11 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD1LF_1LE1RA_0LB1RB_0LD0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19154_12 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD1LG_1LE1RA_0LB1RB_0LD---_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19154_13 : ~halts (TM_from_str "1RB0RF_1RC0LA_1RD0LC_1LE1RG_1LC1RF_0LA0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19154_14 : ~halts (TM_from_str "1RB0RF_1RC0LA_1RD1LA_1LE0RB_1RF0LE_0LG0RC_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
