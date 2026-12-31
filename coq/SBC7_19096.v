(* SBC7_19096.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19096) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19096_00 : ~halts (TM_from_str "1RB0RF_0RC1LG_0LD1LE_1LE0LB_1RA0LF_1LD0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RG_0RD1RE_1RE0RB_1LA0RF_1RD0LB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=- *)
Lemma sbc7_19096_01 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD1LG_1LE0LA_1RA0LC_---1RA_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD1RG_1RE0RA_1LA0RC_---1LA_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G C [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19096_02 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD1RF_1LE0LG_1LF1LD_1RA0RC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD1LF_1RE0RG_1RF1RD_1LA0LC_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_19096_03 : ~halts (TM_from_str "1RB0RF_0RC1RB_1RD1RE_0LE0RG_1LC1LF_0RC0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19096_04 : ~halts (TM_from_str "1RB0RF_0RC1RC_0RD0RB_0RE0LE_1LF1RE_0LE1LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A B C [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19096_05 : ~halts (TM_from_str "1RB0RF_0RC1RC_0RD0RB_0RE0LE_1LF1RG_0LE1LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A B C [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19096_06 : ~halts (TM_from_str "1RB0RF_0RC1RC_1RD0RA_0LE0LE_0LF1LE_1RG1RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19096_07 : ~halts (TM_from_str "1RB0RF_0RC1RC_1RD0RB_1RE0LE_0LD1LF_1LC1LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19096_08 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RG_0LE---_1RF0LB_0LA0RB_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19096_09 : ~halts (TM_from_str "1RB0RF_0RC1RE_0RD---_1LA0RG_1LF0RB_1RF1LD_0LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19096_10 : ~halts (TM_from_str "1RB0RF_0RC1RE_0RD---_1LA0RG_1LF0RB_1RF1LD_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19096_11 : ~halts (TM_from_str "1RB0RF_0RC1RE_0RD---_1LA0RG_1LF0RB_1RF1LD_1LE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_19096_12 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LB0LD_1LE0LG_1RF0LC_0RA0RF_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F E [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_19096_13 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LD0LC_0LE0LG_0RF0LE_1RA---_1RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F A [1] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19096_14 : ~halts (TM_from_str "1RB0RF_0RC1RF_0LD---_1LE1RE_1LA0LB_0RG0RA_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.
