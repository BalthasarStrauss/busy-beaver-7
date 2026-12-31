(* SBC7_16626.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16626) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16626_00 : ~halts (TM_from_str "1RB1RB_0RC0LF_1RD1RE_1LC1RG_1RA1LB_0LE1LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10110 d1=10100 d1a=- *)
Lemma sbc7_16626_01 : ~halts (TM_from_str "1RB1RB_0RC0LF_1RD1RG_1RE0LE_0LB0RA_1LB0RD_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C D [0] [0] [0;1;0;0] [0] [1;0;1;1;0] [1;0;1;0;0] [0;1;1;0;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16626_02 : ~halts (TM_from_str "1RB1RB_0RC0LG_0LD1LF_1LE0RE_1RA0LB_1RD---_0RF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16626_03 : ~halts (TM_from_str "1RB1RB_0RC0LG_0RD0RB_1LE0RA_1LF---_0LG1LB_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D C [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16626_04 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD0LF_0LE0LD_1RF1LC_0RA---_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RG_1RD0RF_0RE0RD_1LF1RC_0LA---_0LD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16626_05 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD0RD_0LE0RD_1RB1LF_0LB0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RG_1RD0LD_0RE0LD_1LB1RF_0RB0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16626_06 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD0RD_0LE0RG_1RB1LF_0LB0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RG_1RD0LD_0RE0LG_1LB1RF_0RB0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16626_07 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD0RD_0LE1LB_1RB1LF_0LB0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RG_1RD0LD_0RE1RB_1LB1RF_0RB0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16626_08 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD0RD_0LE1RA_1LA1LF_0LB---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RG_1RD0LD_0RE1LA_1RA1RF_0RB---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16626_09 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD0RG_1RE0LG_1RF0RD_0LD---_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16626_10 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD1LF_0LE0RB_1RB1LC_0RA---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RG_1RD1RF_0RE0LB_1LB1RC_0LA---_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16626_11 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD1RE_0LE---_1RF0LB_0LA0RG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16626_12 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD1RE_0LE---_1RF0LB_0RA1RD_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E D [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16626_13 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD1RE_0LE---_1RF0LB_0RA1RD_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C F [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_16626_14 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD1RE_0LE---_1RF0LB_0RA1RG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.
