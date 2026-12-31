(* SBC7_15153.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15153) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15153_00 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RB_0LE0LG_1RB1LC_---0RA_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RF_1RD1LB_0RE0RG_1LB1RC_---0LA_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15153_01 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RE_0LE---_1RB0LB_0RE0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15153_02 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RE_0LE0LG_1RB0LB_0RD0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_15153_03 : ~halts (TM_from_str "1RB0RG_0RC1LF_1RD0LG_1LE1RA_0LA0RB_0LE0RE_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C A [0] [0] [0;1;0] [0] [0;0;1;1;0] [1;0;1;1;0] [0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15153_04 : ~halts (TM_from_str "1RB0RG_0RC1LF_1RD0RE_1LE0LB_0LB0LD_0RF1RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E B [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15153_05 : ~halts (TM_from_str "1RB0RG_0RC1LF_1RD1RE_1LC1LB_1RB0LB_0LE0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15153_06 : ~halts (TM_from_str "1RB0RG_0RC1LG_0LD1RA_1RE0LD_1LF0RB_---0LA_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15153_07 : ~halts (TM_from_str "1RB0RG_0RC1LG_0RD0LA_1LE0LA_1LF1LG_1LB---_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RG_0LD0RA_1RE0RA_1RF1RG_1RB---_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15153_08 : ~halts (TM_from_str "1RB0RG_0RC1LG_0RD0LA_1LE0LA_1LF1RA_1LB---_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RG_0LD0RA_1RE0RA_1RF1LA_1RB---_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15153_09 : ~halts (TM_from_str "1RB0RG_0RC1LG_0RD1LC_1LE0LA_1LF1LG_1LB---_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RG_0LD1RC_1RE0RA_1RF1RG_1RB---_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15153_10 : ~halts (TM_from_str "1RB0RG_0RC1LG_0RD1LC_1LE0LA_1LF1RA_1LB---_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RG_0LD1RC_1RE0RA_1RF1LA_1RB---_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15153_11 : ~halts (TM_from_str "1RB0RG_0RC1LG_1RD0LG_0LE1RD_1RB1LF_1LB0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RG_1LD0RG_0RE1LD_1LB1RF_1RB0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_15153_12 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD0RE_0LE1RE_1RA0LF_0RE1LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_15153_13 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD1RE_0LE1LB_1RA0LF_0LB1LD_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_15153_14 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD1RE_0LE1LB_1RA0LF_1RC1LD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.
