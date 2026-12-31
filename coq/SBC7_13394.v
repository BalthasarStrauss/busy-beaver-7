(* SBC7_13394.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13394) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13394_00 : ~halts (TM_from_str "1RB0LC_0LC0LF_1RD1LB_0RE0LG_1RA1RC_0RE---_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13394_01 : ~halts (TM_from_str "1RB0LC_0LC0LF_1RD1LB_0RE0RF_1RA1RC_0RE0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13394_02 : ~halts (TM_from_str "1RB0LC_0LC0LF_1RD1LB_0RE0RF_1RA1RC_0RE1LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13394_03 : ~halts (TM_from_str "1RB0LC_0LC0LF_1RD1LB_0RE1LF_1RA1RC_0RE0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13394_04 : ~halts (TM_from_str "1RB0LC_0LC0LF_1RD1LB_0RE1LG_1RA1RC_0RE---_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13394_05 : ~halts (TM_from_str "1RB0LC_0LC0LG_0LF1RD_0RE---_1LD1RF_1LG0RA_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RG_0RF1LD_0LE---_1RD1LF_1RG0LA_1RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13394_06 : ~halts (TM_from_str "1RB0LC_0LC0LG_0RE1LD_1LB0LE_1RF---_0RA1LD_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RG_0LE1RD_1RB0RE_1LF---_0LA1RD_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13394_07 : ~halts (TM_from_str "1RB0LC_0LC0LG_0RE1LD_1LB0LE_1RF---_0RA1LD_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RG_0LE1RD_1RB0RE_1LF---_0LA1RD_0RC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13394_08 : ~halts (TM_from_str "1RB0LC_0LC0LG_1RE1LD_1LB0RF_0RD1LA_0LC1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RG_1LE1RD_1RB0LF_0LD1RA_0RC1LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13394_09 : ~halts (TM_from_str "1RB0LC_0LC0LG_1RF1LD_1LE0RB_1RF0LB_0RD1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RG_1LF1RD_1RE0LB_1LF0RB_0LD1RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13394_10 : ~halts (TM_from_str "1RB0LC_0LC0LG_1RF1LD_1LE0RB_1RF0LB_0RD1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RG_1LF1RD_1RE0LB_1LF0RB_0LD1RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13394_11 : ~halts (TM_from_str "1RB0LC_0LC0RA_1LF0RD_1RE0LG_0RB---_0LD1LC_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LA_1RF0LD_1LE0RG_0LB---_0RD1RC_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13394_12 : ~halts (TM_from_str "1RB0LC_0LC0RA_1LF0RD_1RE0LG_0RB---_0LD1LC_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LA_1RF0LD_1LE0RG_0LB---_0RD1RC_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13394_13 : ~halts (TM_from_str "1RB0LC_0LC0RA_1LF0RD_1RE0LG_0RB---_0LD1LC_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LA_1RF0LD_1LE0RG_0LB---_0RD1RC_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13394_14 : ~halts (TM_from_str "1RB0LC_0LC0RA_1LF0RD_1RE0LG_0RB---_0LD1LC_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LA_1RF0LD_1LE0RG_0LB---_0RD1RC_0RC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.
