(* SBC7_14202.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14202) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14202_00 : ~halts (TM_from_str "1RB0LF_1LC0LE_1RD0LD_1RA0LA_0RG0RC_1RB0RE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14202_01 : ~halts (TM_from_str "1RB0LF_1LC0LE_1RF0LD_1RE1LB_1RA1LG_0RE0LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RE_1LF0RD_1LE1RB_1LA1RG_0LE0RC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_14202_02 : ~halts (TM_from_str "1RB0LF_1LC0LE_1RF1LD_1LE---_0RA0RG_0LB1RD_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E E B [1] [1] [1;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_14202_03 : ~halts (TM_from_str "1RB0LF_1LC0LE_1RF1LD_1LE---_0RA0RG_0LB1RE_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E E B [1] [1] [1;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14202_04 : ~halts (TM_from_str "1RB0LF_1LC0LE_1RG0LD_1LA0RG_0LA0RF_1LB---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RE_1LG0RD_1RA0LG_0RA0LF_1RB---_1LD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14202_05 : ~halts (TM_from_str "1RB0LF_1LC0LF_0RA0LD_1LE---_1RA0LG_1RD1RC_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RF_0LA0RD_1RE---_1LA0RG_1LD1LC_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14202_06 : ~halts (TM_from_str "1RB0LF_1LC0LF_0RA0LD_1LE0LG_0LC1LA_1RC0RF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14202_07 : ~halts (TM_from_str "1RB0LF_1LC0LF_0RA0LD_1LE0LG_0LC1LA_1RC0RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14202_08 : ~halts (TM_from_str "1RB0LF_1LC0LF_0RA0LD_1LE1LG_0LC1LA_1RC0RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14202_09 : ~halts (TM_from_str "1RB0LF_1LC0LF_1LD0LC_0LE1LA_0RA0LG_1RE0RF_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14202_10 : ~halts (TM_from_str "1RB0LF_1LC0LF_1LD0LC_0LE1LA_0RA0LG_1RE0RF_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14202_11 : ~halts (TM_from_str "1RB0LF_1LC0LF_1RA0LD_0RE0LA_0LC0RF_1RB0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14202_12 : ~halts (TM_from_str "1RB0LF_1LC0LF_1RA0LD_1RE1LG_1RB---_0LD0RC_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RF_1LA0RD_1LE1RG_1LB---_0RD0LC_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14202_13 : ~halts (TM_from_str "1RB0LF_1LC0LF_1RF0LD_0RE0LA_0LC0RF_1RB0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14202_14 : ~halts (TM_from_str "1RB0LF_1LC0LG_0LA0LD_1RE1LB_0RF1LF_0LA0RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RG_0RA0RD_1LE1RB_0LF1RF_0RA0LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F B [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
